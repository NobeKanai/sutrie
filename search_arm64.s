//go:build arm64

#include "textflag.h"

// Baseline ARMv8.0-A + AdvSIMD (NEON) assembly kernels for sutrie.
//
// Register discipline: R18 (platform register on Darwin/Windows), R27 (assembler
// temporary), R28 (g), R29 (FP), R30 (LR), and RSP are never modified.
//
// All kernels assume:
//   - nodes backing buffer has >= 32 trailing zero-padded bytes (nodesPaddingBytes)
//   - bitmap.bits backing array has >= 1 trailing zero uint64 word (8 bytes)
//   - sel16[t] = (byteOff << 3) | remBias for every 16th set bit (16*t + 1)

// func indexByteNEONAsm(ptr *byte, length int32, b byte) int32
// 16-byte NEON VCMEQ + VSHRN $4 narrowing movemask. Assumes length >= 1 and
// >= 16 trailing padded bytes on ptr.
TEXT ·indexByteNEONAsm(SB), NOSPLIT, $0-20
	MOVD  ptr+0(FP), R0
	MOVWU length+8(FP), R1
	MOVBU b+12(FP), R2

	VDUP  R2, V0.B16
	MOVD  $0, R3
	CMP   $16, R1
	BLS   ib_tail

ib_loop:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	CBNZ  R4, ib_found
	ADD   $16, R3
	SUB   $16, R1
	CMP   $16, R1
	BHI   ib_loop

ib_tail:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	MOVD  $64, R5
	SUB   R1<<2, R5, R5
	MVN   ZR, R6
	LSR   R5, R6, R6
	ANDS  R6, R4, R4
	BEQ   ib_notfound

ib_found:
	RBIT  R4, R4
	CLZ   R4, R4
	ADD   R4>>2, R3, R3
	MOVW  R3, ret+16(FP)
	RET

ib_notfound:
	MOVW  $-1, R3
	MOVW  R3, ret+16(FP)
	RET

// func selectPairSel16Asm(bits *uint64, sel16 *int32, nth int32, precompPtr *byte) (p1, p2 int32)
// Zero-ranks packed sel16 selectPair using direct dual-load NEON VCNT,
// branchless 64 - CLZ byte selection, and same-window RBIT+CLZ next-bit search.
TEXT ·selectPairSel16Asm(SB), NOSPLIT, $0-40
	MOVD  bits+0(FP), R8
	MOVD  sel16+8(FP), R9
	MOVWU nth+16(FP), R0
	MOVD  precompPtr+24(FP), R16

	MOVD  $0x0101010101010101, R19
	MOVD  $0x8080808080808080, R20
	MOVD  $64, R21

	SUB   $1, R0, R1
	LSR   $4, R1, R2
	AND   $15, R1, R5
	MOVWU (R9)(R2<<2), R2
	LSR   $3, R2, R3
	AND   $7, R2, R4
	ADD   R4, R5, R5

sp_loop:
	ADD   R3, R8, R1
	MOVD  (R1), R6
	FMOVD (R1), F0

	VCNT  V0.B8, V0.B8
	ORR   $0x80, R5, R10
	MUL   R19, R10, R10
	LSR   $1, R6, R17

	FMOVD F0, R7
	MUL   R19, R7, R7

	SUB   R7, R10, R0
	ANDS  R20, R0, R0
	BMI   sp_advance

	CLZ   R0, R0
	SUB   R0, R21, R0

	LSL   $8, R7, R7
	LSR   R0, R7, R7
	AND   $0xff, R7, R7
	SUB   R7, R5, R5

	LSR   R0, R6, R11
	AND   $0xff, R11, R11
	ORR   R5<<8, R11, R11
	MOVBU (R16)(R11), R11

	ADD   R3<<3, R0, R2
	LSR   R0, R17, R17
	ADD   R11, R2, R2
	MOVW  R2, p1+32(FP)

	LSR   R11, R17, R17
	CBZ   R17, sp_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   $1, R2, R2
	ADD   R17, R2, R2
	MOVW  R2, p2+36(FP)
	RET

sp_advance:
	LSR   $56, R7, R0
	SUB   R0, R5, R5
	ADD   $8, R3
	B     sp_loop

sp_next_word:
	ADD   $8, R3
	MOVD  (R8)(R3), R17
	CBZ   R17, sp_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   R3<<3, R17, R17
	MOVW  R17, p2+36(FP)
	RET

// func searchFusedNEONAsm(nodes *byte, bits *uint64, sel16 *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) (outNode, outFirst, outAfter int32)
// Fused exact-search kernel:
//   - Degree 1 scalar fast path (preserves out-of-order k=fc speculation)
//   - Degree 2..8 pure-GPR 8-byte SWAR (zero GPR<->NEON crossing)
//   - Degree > 8 16-byte NEON VCMEQ + VSHRN $4 loop
//   - Zero-ranks packed sel16 + direct dual-load NEON VCNT + 64 - CLZ + precomp
TEXT ·searchFusedNEONAsm(SB), NOSPLIT, $0-68
	MOVD  nodes+0(FP), R8
	MOVD  bits+8(FP), R9
	MOVD  sel16+16(FP), R10
	MOVW  firstChild+24(FP), R12
	MOVW  afterLastChild+28(FP), R13
	MOVD  sPtr+32(FP), R14
	MOVD  sLen+40(FP), R15
	MOVD  precompPtr+48(FP), R16

	MOVW  $-1, R22
	CBZ   R15, sf_done

	MOVD  $0x0101010101010101, R19
	MOVD  $0x8080808080808080, R20
	MOVD  $64, R21
	MVN   ZR, R23

sf_char_loop:
	SUBS  R12, R13, R1
	BLE   sf_notfound

	MOVBU.P 1(R14), R2
	CMP   $1, R1
	BNE   sf_multi
	MOVBU (R8)(R12), R3
	CMP   R2, R3
	BNE   sf_notfound
	MOVD  R12, R22
	B     sf_select

sf_multi:
	ADD   R12, R8, R0
	CMP   $8, R1
	BHI   sf_neon

	MOVD  (R0), R4
	MUL   R19, R2, R5
	EOR   R5, R4, R4
	SUB   R19, R4, R6
	BIC   R4, R6, R6
	AND   R20, R6, R6
	SUB   R1<<3, R21, R5
	LSR   R5, R23, R7
	ANDS  R7, R6, R6
	BEQ   sf_notfound
	RBIT  R6, R6
	CLZ   R6, R6
	ADD   R6>>3, R12, R22
	B     sf_select

sf_neon:
	VDUP  R2, V0.B16
	MOVD  $0, R3
	CMP   $16, R1
	BLS   sf_tail16

sf_loop16:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	CBNZ  R4, sf_found16
	ADD   $16, R3
	SUB   $16, R1
	CMP   $16, R1
	BHI   sf_loop16

sf_tail16:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	SUB   R1<<2, R21, R5
	LSR   R5, R23, R6
	ANDS  R6, R4, R4
	BEQ   sf_notfound

sf_found16:
	RBIT  R4, R4
	CLZ   R4, R4
	ADD   R4>>2, R3, R3
	ADD   R3, R12, R22

sf_select:
	LSR   $4, R22, R0
	AND   $15, R22, R5
	MOVWU (R10)(R0<<2), R2
	LSR   $3, R2, R3
	AND   $7, R2, R4
	ADD   R4, R5, R5

sf_sel_loop:
	ADD   R3, R9, R1
	MOVD  (R1), R6
	FMOVD (R1), F0

	VCNT  V0.B8, V0.B8
	ORR   $0x80, R5, R11
	MUL   R19, R11, R11
	LSR   $1, R6, R17
	LSL   $3, R3, R12
	SUB   R22, R12, R12

	FMOVD F0, R7
	MUL   R19, R7, R7

	SUB   R7, R11, R0
	ANDS  R20, R0, R0
	BMI   sf_advance

	CLZ   R0, R0
	SUB   R0, R21, R0

	LSL   $8, R7, R7
	LSR   R0, R7, R7
	AND   $0xff, R7, R7
	SUB   R7, R5, R5

	LSR   R0, R6, R11
	AND   $0xff, R11, R11
	ORR   R5<<8, R11, R11
	MOVBU (R16)(R11), R11

	ADD   R0, R12, R12
	LSR   R0, R17, R17

	ADD   R11, R12, R12
	LSR   R11, R17, R17
	CBZ   R17, sf_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   R17, R12, R13
	SUBS  $1, R15
	BNE   sf_char_loop
	B     sf_done

sf_advance:
	LSR   $56, R7, R0
	SUB   R0, R5, R5
	ADD   $8, R3
	B     sf_sel_loop

sf_next_word:
	ADD   $8, R3
	MOVD  (R9)(R3), R17
	CBZ   R17, sf_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   R3<<3, R17, R13
	SUB   R22, R13, R13
	SUB   $1, R13
	SUBS  $1, R15
	BNE   sf_char_loop

sf_done:
	MOVW  R22, outNode+56(FP)
	MOVW  R12, outFirst+60(FP)
	MOVW  R13, outAfter+64(FP)
	RET

sf_notfound:
	MOVW  $-1, R0
	MOVW  R0, outNode+56(FP)
	MOVW  ZR, outFirst+60(FP)
	MOVW  ZR, outAfter+64(FP)
	RET

// func searchPrefixFusedNEONAsm(nodes *byte, bits *uint64, sel16 *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) int
// Fused longest-prefix kernel with branchless CSEL leaf updates and zero stack
// spills inside the traversal loop.
TEXT ·searchPrefixFusedNEONAsm(SB), NOSPLIT, $0-80
	MOVD  nodes+0(FP), R8
	MOVD  bits+8(FP), R9
	MOVD  sel16+16(FP), R10
	MOVD  leaves+24(FP), R11
	MOVW  firstChild+40(FP), R12
	MOVW  afterLastChild+44(FP), R13
	MOVD  sPtr+48(FP), R14
	MOVD  sLen+56(FP), R15
	MOVD  precompPtr+64(FP), R16

	MOVD  $0, R24
	CBZ   R15, spf_done
	MOVD  R14, R25
	ADD   R14, R15, R15
	MOVD  leavesLen+32(FP), R26
	MOVD  $0x0101010101010101, R19
	MOVD  $0x8080808080808080, R20
	MOVD  $64, R21
	MVN   ZR, R23

spf_char_loop:
	SUBS  R12, R13, R1
	BLE   spf_done

	MOVBU.P 1(R14), R2
	CMP   $1, R1
	BNE   spf_multi
	MOVBU (R8)(R12), R3
	CMP   R2, R3
	BNE   spf_done
	MOVD  R12, R22
	B     spf_check_leaf

spf_multi:
	ADD   R12, R8, R0
	CMP   $8, R1
	BHI   spf_neon

	MOVD  (R0), R4
	MUL   R19, R2, R5
	EOR   R5, R4, R4
	SUB   R19, R4, R6
	BIC   R4, R6, R6
	AND   R20, R6, R6
	SUB   R1<<3, R21, R5
	LSR   R5, R23, R7
	ANDS  R7, R6, R6
	BEQ   spf_done
	RBIT  R6, R6
	CLZ   R6, R6
	ADD   R6>>3, R12, R22
	B     spf_check_leaf

spf_neon:
	VDUP  R2, V0.B16
	MOVD  $0, R3
	CMP   $16, R1
	BLS   spf_tail16

spf_loop16:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	CBNZ  R4, spf_found16
	ADD   $16, R3
	SUB   $16, R1
	CMP   $16, R1
	BHI   spf_loop16

spf_tail16:
	ADD   R3, R0, R7
	VLD1  (R7), [V1.B16]
	VCMEQ V0.B16, V1.B16, V1.B16
	VSHRN $4, V1.H8, V1.B8
	FMOVD F1, R4
	SUB   R1<<2, R21, R5
	LSR   R5, R23, R6
	ANDS  R6, R4, R4
	BEQ   spf_done

spf_found16:
	RBIT  R4, R4
	CLZ   R4, R4
	ADD   R4>>2, R3, R3
	ADD   R3, R12, R22

spf_check_leaf:
	LSR   $6, R22, R0
	CMP   R26, R0
	BGE   spf_after_leaf
	MOVD  (R11)(R0<<3), R2
	LSR   R22, R2, R2
	TST   $1, R2
	SUB   R25, R14, R3
	CSEL  NE, R3, R24, R24

spf_after_leaf:
	CMP   R15, R14
	BHS   spf_done

	LSR   $4, R22, R0
	AND   $15, R22, R5
	MOVWU (R10)(R0<<2), R2
	LSR   $3, R2, R3
	AND   $7, R2, R4
	ADD   R4, R5, R5

spf_sel_loop:
	ADD   R3, R9, R1
	MOVD  (R1), R6
	FMOVD (R1), F0

	VCNT  V0.B8, V0.B8
	ORR   $0x80, R5, R4
	MUL   R19, R4, R4
	LSR   $1, R6, R17
	LSL   $3, R3, R12
	SUB   R22, R12, R12

	FMOVD F0, R7
	MUL   R19, R7, R7

	SUB   R7, R4, R0
	ANDS  R20, R0, R0
	BMI   spf_advance

	CLZ   R0, R0
	SUB   R0, R21, R0

	LSL   $8, R7, R7
	LSR   R0, R7, R7
	AND   $0xff, R7, R7
	SUB   R7, R5, R5

	LSR   R0, R6, R1
	AND   $0xff, R1, R1
	ORR   R5<<8, R1, R1
	MOVBU (R16)(R1), R1

	ADD   R0, R12, R12
	LSR   R0, R17, R17

	ADD   R1, R12, R12
	LSR   R1, R17, R17
	CBZ   R17, spf_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   R17, R12, R13
	B     spf_char_loop

spf_advance:
	LSR   $56, R7, R0
	SUB   R0, R5, R5
	ADD   $8, R3
	B     spf_sel_loop

spf_next_word:
	ADD   $8, R3
	MOVD  (R9)(R3), R17
	CBZ   R17, spf_next_word
	RBIT  R17, R17
	CLZ   R17, R17
	ADD   R3<<3, R17, R13
	SUB   R22, R13, R13
	SUB   $1, R13
	B     spf_char_loop

spf_done:
	MOVD  R24, ret+72(FP)
	RET
