//go:build amd64

#include "textflag.h"

// func cpuid(eaxArg, ecxArg uint32) (eax, ebx, ecx, edx uint32)
TEXT ·cpuid(SB), NOSPLIT, $0-24
	MOVL eaxArg+0(FP), AX
	MOVL ecxArg+4(FP), CX
	CPUID
	MOVL AX, eax+8(FP)
	MOVL BX, ebx+12(FP)
	MOVL CX, ecx+16(FP)
	MOVL DX, edx+20(FP)
	RET

// func xgetbv(ecxArg uint32) (eax, edx uint32)
TEXT ·xgetbv(SB), NOSPLIT, $0-16
	MOVL ecxArg+0(FP), CX
	XGETBV
	MOVL AX, eax+8(FP)
	MOVL DX, edx+12(FP)
	RET

// func indexByteSSE2Asm(ptr *byte, length int32, b byte) int32
// Pure baseline x86-64 SSE2 (no BMI1/BMI2/AVX2). Assumes >= 16 trailing padded bytes.
TEXT ·indexByteSSE2Asm(SB), NOSPLIT, $0-20
	MOVQ    ptr+0(FP), SI
	MOVL    length+8(FP), CX
	MOVBLZX b+12(FP), AX

	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0

	XORL DX, DX
	CMPL CX, $16
	JBE  sse2_tail

sse2_loop:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	TESTL    AX, AX
	JNZ      sse2_found
	ADDL     $16, DX
	SUBL     $16, CX
	CMPL     CX, $16
	JA       sse2_loop

sse2_tail:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	MOVL     $1, BX
	SHLL     CL, BX
	DECL     BX
	ANDL     BX, AX
	JZ       sse2_notfound

sse2_found:
	BSFL AX, AX
	ADDL DX, AX
	MOVL AX, ret+16(FP)
	RET

sse2_notfound:
	MOVL $-1, ret+16(FP)
	RET

// func indexByteHybridAVX2Asm(ptr *byte, length int32, b byte) int32
// Uses AVX2 32-byte chunks (caller handles len<=16 via SSE2 or enters here for >16).
// Assumes >= 32 trailing padded bytes. Requires AVX2 + BMI1.
TEXT ·indexByteHybridAVX2Asm(SB), NOSPLIT, $0-20
	MOVQ    ptr+0(FP), SI
	MOVL    length+8(FP), CX
	MOVBLZX b+12(FP), AX

	CMPL CX, $16
	JA   hyb_avx2

	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0
	MOVOU     (SI), X1
	PCMPEQB   X0, X1
	PMOVMSKB  X1, AX
	MOVL      $1, BX
	SHLL      CL, BX
	DECL      BX
	ANDL      BX, AX
	JZ        hyb_notfound_sse
	TZCNTL    AX, AX
	MOVL      AX, ret+16(FP)
	RET

hyb_notfound_sse:
	MOVL $-1, ret+16(FP)
	RET

hyb_avx2:
	MOVD         AX, X0
	VPBROADCASTB X0, Y0
	XORL         DX, DX
	CMPL         CX, $32
	JBE          hyb_avx2_tail

hyb_avx2_loop:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	TESTL     AX, AX
	JNZ       hyb_avx2_found
	ADDL      $32, DX
	SUBL      $32, CX
	CMPL      CX, $32
	JA        hyb_avx2_loop

hyb_avx2_tail:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	MOVQ      $1, BX
	SHLQ      CL, BX
	DECQ      BX
	ANDL      BX, AX
	JZ        hyb_avx2_notfound

hyb_avx2_found:
	TZCNTL AX, AX
	ADDL   DX, AX
	VZEROUPPER
	MOVL   AX, ret+16(FP)
	RET

hyb_avx2_notfound:
	VZEROUPPER
	MOVL $-1, ret+16(FP)
	RET

// func selectPairBMI2Asm(bits *uint64, ranks *int32, sl *int32, nth int32) (p1, p2 int32)
// Uses sl sampled every 32 ones (nth >> 5) + BMI2 PDEPQ + BMI1 TZCNTQ.
TEXT ·selectPairBMI2Asm(SB), NOSPLIT, $0-40
	MOVQ bits+0(FP), R8
	MOVQ ranks+8(FP), R9
	MOVQ sl+16(FP), R10
	MOVL nth+24(FP), BX

	MOVL BX, AX
	SHRL $5, AX
	MOVL (R10)(AX*4), SI
	MOVL 4(R10)(AX*4), DI

	CMPL SI, DI
	JGE  spb_found
	CMPL 4(R9)(SI*4), BX
	JGE  spb_found
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  spb_scan1
spb_scan8:
	CMPL 32(R9)(SI*4), BX
	JGE  spb_scan1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   spb_scan8

spb_scan1:
	CMPL SI, DI
	JGE  spb_found
	CMPL 4(R9)(SI*4), BX
	JGE  spb_found
	INCL SI
	JMP  spb_scan1

spb_found:
	MOVQ (R8)(SI*8), R11
	MOVL BX, CX
	SUBL (R9)(SI*4), CX
	DECL CX

	MOVQ   $1, DX
	SHLQ   CL, DX
	PDEPQ  R11, DX, DX
	TZCNTQ DX, AX

	MOVL SI, R12
	SHLL $6, R12
	ADDL AX, R12
	MOVL R12, p1+32(FP)

	MOVQ  R11, R13
	SHRQ  $1, R13
	MOVL  AX, CX
	SHRQ  CL, R13
	TESTQ R13, R13
	JZ    spb_next_word

	TZCNTQ R13, R14
	LEAL   1(R12)(R14*1), R14
	MOVL   R14, p2+36(FP)
	RET

spb_next_word:
	INCL  SI
	MOVQ  (R8)(SI*8), R13
	TESTQ R13, R13
	JZ    spb_next_word
	TZCNTQ R13, R14
	SHLL  $6, SI
	ADDL  SI, R14
	MOVL  R14, p2+36(FP)
	RET

// func searchFusedHybridAVX2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int) (outNode, outFirst, outAfter int32)
// Tier A (Intel Haswell+ / AMD Zen 3+ with AVX2 + BMI1 + BMI2):
//   - Fast path for degree 1
//   - SSE2 (<= 16 bytes, no VZEROUPPER) / AVX2 (> 16 bytes) edge scan
//   - sl32 + BMI2 PDEPQ/TZCNTQ + same-word next-bit selectPair
TEXT ·searchFusedHybridAVX2BMI2Asm(SB), NOSPLIT, $0-68
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+32(FP), R12
	MOVL afterLastChild+36(FP), R13
	MOVQ sPtr+40(FP), R14
	MOVQ sLen+48(FP), R15

	MOVL  $-1, BX
	TESTQ R15, R15
	JZ    sfh_done

sfh_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  sfh_notfound

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  sfh_multi
	CMPB (R8)(R12*1), AL
	JNE  sfh_notfound
	MOVL R12, BX
	JMP  sfh_select

sfh_multi:
	LEAQ (R8)(R12*1), SI
	CMPL CX, $16
	JA   sfh_avx2

	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0
	MOVOU     (SI), X1
	PCMPEQB   X0, X1
	PMOVMSKB  X1, AX
	MOVL      $1, BX
	SHLL      CL, BX
	DECL      BX
	ANDL      BX, AX
	JZ        sfh_notfound
	TZCNTL    AX, AX
	LEAL      (R12)(AX*1), BX
	JMP       sfh_select

sfh_avx2:
	MOVD         AX, X0
	VPBROADCASTB X0, Y0
	XORL         DX, DX
	CMPL         CX, $32
	JBE          sfh_avx2_tail

sfh_avx2_loop:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	TESTL     AX, AX
	JNZ       sfh_avx2_found
	ADDL      $32, DX
	SUBL      $32, CX
	CMPL      CX, $32
	JA        sfh_avx2_loop

sfh_avx2_tail:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	MOVQ      $1, BX
	SHLQ      CL, BX
	DECQ      BX
	ANDL      BX, AX
	JZ        sfh_avx2_notfound

sfh_avx2_found:
	TZCNTL AX, AX
	ADDL   DX, AX
	LEAL   (R12)(AX*1), BX
	VZEROUPPER

sfh_select:
	LEAL 1(BX), DX

	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  sfh_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sfh_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  sfh_scan_1
sfh_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  sfh_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   sfh_scan_8

sfh_scan_1:
	CMPL SI, DI
	JGE  sfh_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sfh_found_word
	INCL SI
	JMP  sfh_scan_1

sfh_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ   $1, DI
	SHLQ   CL, DI
	PDEPQ  AX, DI, DI
	TZCNTQ DI, CX

	MOVL SI, R12
	SHLL $6, R12
	ADDL CX, R12

	SHRQ  $1, AX
	SHRQ  CL, AX
	TESTQ AX, AX
	JZ    sfh_next_word

	TZCNTQ AX, R13
	LEAL   1(R12)(R13*1), R13
	JMP    sfh_have_pair

sfh_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), AX
	TESTQ AX, AX
	JZ    sfh_next_word
	TZCNTQ AX, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13

sfh_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13

	DECQ R15
	JNZ  sfh_char_loop

sfh_done:
	MOVL BX, outNode+56(FP)
	MOVL R12, outFirst+60(FP)
	MOVL R13, outAfter+64(FP)
	RET

sfh_avx2_notfound:
	VZEROUPPER
sfh_notfound:
	MOVL $-1, outNode+56(FP)
	MOVL $0, outFirst+60(FP)
	MOVL $0, outAfter+64(FP)
	RET

// func searchFusedSSE2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int) (outNode, outFirst, outAfter int32)
// Tier B (BMI1 + fast BMI2 without AVX2): SSE2 edge scan + BMI2 PDEPQ/TZCNTQ.
TEXT ·searchFusedSSE2BMI2Asm(SB), NOSPLIT, $0-68
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+32(FP), R12
	MOVL afterLastChild+36(FP), R13
	MOVQ sPtr+40(FP), R14
	MOVQ sLen+48(FP), R15

	MOVL  $-1, BX
	TESTQ R15, R15
	JZ    sfs_done

sfs_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  sfs_notfound

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  sfs_multi
	CMPB (R8)(R12*1), AL
	JNE  sfs_notfound
	MOVL R12, BX
	JMP  sfs_select

sfs_multi:
	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0

	LEAQ (R8)(R12*1), SI
	XORL DX, DX
	CMPL CX, $16
	JBE  sfs_sse2_tail

sfs_sse2_loop:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	TESTL    AX, AX
	JNZ      sfs_sse2_found
	ADDL     $16, DX
	SUBL     $16, CX
	CMPL     CX, $16
	JA       sfs_sse2_loop

sfs_sse2_tail:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	MOVL     $1, BX
	SHLL     CL, BX
	DECL     BX
	ANDL     BX, AX
	JZ       sfs_notfound

sfs_sse2_found:
	TZCNTL AX, AX
	ADDL   DX, AX
	LEAL   (R12)(AX*1), BX

sfs_select:
	LEAL 1(BX), DX

	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  sfs_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sfs_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  sfs_scan_1
sfs_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  sfs_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   sfs_scan_8

sfs_scan_1:
	CMPL SI, DI
	JGE  sfs_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sfs_found_word
	INCL SI
	JMP  sfs_scan_1

sfs_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ   $1, DI
	SHLQ   CL, DI
	PDEPQ  AX, DI, DI
	TZCNTQ DI, CX

	MOVL SI, R12
	SHLL $6, R12
	ADDL CX, R12

	SHRQ  $1, AX
	SHRQ  CL, AX
	TESTQ AX, AX
	JZ    sfs_next_word

	TZCNTQ AX, R13
	LEAL   1(R12)(R13*1), R13
	JMP    sfs_have_pair

sfs_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), AX
	TESTQ AX, AX
	JZ    sfs_next_word
	TZCNTQ AX, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13

sfs_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13

	DECQ R15
	JNZ  sfs_char_loop

sfs_done:
	MOVL BX, outNode+56(FP)
	MOVL R12, outFirst+60(FP)
	MOVL R13, outAfter+64(FP)
	RET

sfs_notfound:
	MOVL $-1, outNode+56(FP)
	MOVL $0, outFirst+60(FP)
	MOVL $0, outAfter+64(FP)
	RET

// func searchFusedNoBMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) (outNode, outFirst, outAfter int32)
// Tier C (baseline amd64 v1 — SSE2 + Broadword select64, ZERO BMI1/BMI2/AVX2).
// Used on AMD Zen 1/2, Hygon Dhyana (slow microcoded PDEP), and pre-Haswell CPUs.
TEXT ·searchFusedNoBMI2Asm(SB), NOSPLIT, $0-76
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+32(FP), R12
	MOVL afterLastChild+36(FP), R13
	MOVQ sPtr+40(FP), R14
	MOVQ sLen+48(FP), R15

	MOVL  $-1, BX
	TESTQ R15, R15
	JZ    nb_done

nb_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  nb_notfound

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  nb_multi
	CMPB (R8)(R12*1), AL
	JNE  nb_notfound
	MOVL R12, BX
	JMP  nb_select

nb_multi:
	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0

	LEAQ (R8)(R12*1), SI
	XORL DX, DX
	CMPL CX, $16
	JBE  nb_sse2_tail

nb_sse2_loop:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	TESTL    AX, AX
	JNZ      nb_sse2_found
	ADDL     $16, DX
	SUBL     $16, CX
	CMPL     CX, $16
	JA       nb_sse2_loop

nb_sse2_tail:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	MOVL     $1, BX
	SHLL     CL, BX
	DECL     BX
	ANDL     BX, AX
	JZ       nb_notfound

nb_sse2_found:
	BSFL AX, AX
	ADDL DX, AX
	LEAL (R12)(AX*1), BX

nb_select:
	LEAL 1(BX), DX

	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  nb_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  nb_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  nb_scan_1
nb_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  nb_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   nb_scan_8

nb_scan_1:
	CMPL SI, DI
	JGE  nb_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  nb_found_word
	INCL SI
	JMP  nb_scan_1

nb_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ AX, R12

	// Broadword byte-prefix popcount (Vigna select64)
	MOVQ $0xaaaaaaaaaaaaaaaa, DI
	ANDQ AX, DI
	SHRQ $1, DI
	SUBQ DI, AX

	MOVQ $0x3333333333333333, DI
	MOVQ AX, DX
	SHRQ $2, DX
	ANDQ DI, AX
	ANDQ DI, DX
	ADDQ DX, AX

	MOVQ  AX, DX
	SHRQ  $4, DX
	ADDQ  DX, AX
	MOVQ  $0x0f0f0f0f0f0f0f0f, DI
	ANDQ  DI, AX
	MOVQ  $0x0101010101010101, R13
	IMULQ R13, AX

	MOVQ  CX, DX
	IMULQ R13, DX
	MOVQ  $0x8080808080808080, DI
	ORQ   DI, DX
	SUBQ  AX, DX
	ANDQ  DI, DX
	SHRQ  $7, DX
	IMULQ R13, DX
	SHRQ  $56, DX

	MOVQ CX, R13
	LEAL (DX*8), CX

	SHLQ    $8, AX
	SHRQ    CL, AX
	MOVBLZX AL, AX
	SUBL    AX, R13

	MOVQ    R12, AX
	SHRQ    CL, AX
	MOVBLZX AL, AX

	SHLL    $8, R13
	ORL     AX, R13
	MOVQ    precompPtr+56(FP), DI
	MOVBLZX (DI)(R13*1), AX
	ADDL    CX, AX

	MOVL SI, DX
	SHLL $6, DX
	ADDL AX, DX

	MOVL  AX, CX
	SHRQ  $1, R12
	SHRQ  CL, R12
	TESTQ R12, R12
	JZ    nb_next_word

	BSFQ R12, R13
	LEAL 1(DX)(R13*1), R13
	MOVL DX, R12
	JMP  nb_have_pair

nb_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), R12
	TESTQ R12, R12
	JZ    nb_next_word
	BSFQ  R12, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13
	MOVL  DX, R12

nb_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13

	DECQ R15
	JNZ  nb_char_loop

nb_done:
	MOVL BX, outNode+64(FP)
	MOVL R12, outFirst+68(FP)
	MOVL R13, outAfter+72(FP)
	RET

nb_notfound:
	MOVL $-1, outNode+64(FP)
	MOVL $0, outFirst+68(FP)
	MOVL $0, outAfter+72(FP)
	RET

// func searchPrefixFusedHybridAVX2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int) int
TEXT ·searchPrefixFusedHybridAVX2BMI2Asm(SB), NOSPLIT, $0-80
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+48(FP), R12
	MOVL afterLastChild+52(FP), R13
	MOVQ sPtr+56(FP), R14
	MOVQ sLen+64(FP), R15

	MOVQ  $0, ret+72(FP)
	TESTQ R15, R15
	JZ    sph_done
	ADDQ  R14, R15 // R15 = end pointer (sPtr + sLen)

sph_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  sph_done

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  sph_multi
	CMPB (R8)(R12*1), AL
	JNE  sph_done
	MOVL R12, BX
	JMP  sph_check_leaf

sph_multi:
	LEAQ (R8)(R12*1), SI
	CMPL CX, $16
	JA   sph_avx2

	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0
	MOVOU     (SI), X1
	PCMPEQB   X0, X1
	PMOVMSKB  X1, AX
	MOVL      $1, BX
	SHLL      CL, BX
	DECL      BX
	ANDL      BX, AX
	JZ        sph_done
	TZCNTL    AX, AX
	LEAL      (R12)(AX*1), BX
	JMP       sph_check_leaf

sph_avx2:
	MOVD         AX, X0
	VPBROADCASTB X0, Y0
	XORL         DX, DX
	CMPL         CX, $32
	JBE          sph_avx2_tail

sph_avx2_loop:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	TESTL     AX, AX
	JNZ       sph_avx2_found
	ADDL      $32, DX
	SUBL      $32, CX
	CMPL      CX, $32
	JA        sph_avx2_loop

sph_avx2_tail:
	VMOVDQU   (SI)(DX*1), Y1
	VPCMPEQB  Y0, Y1, Y1
	VPMOVMSKB Y1, AX
	MOVQ      $1, BX
	SHLQ      CL, BX
	DECQ      BX
	ANDL      BX, AX
	JZ        sph_avx2_notfound

sph_avx2_found:
	TZCNTL AX, AX
	ADDL   DX, AX
	LEAL   (R12)(AX*1), BX
	VZEROUPPER

sph_check_leaf:
	MOVL BX, AX
	SHRL $6, AX
	CMPQ AX, leavesLen+40(FP)
	JGE  sph_after_leaf
	MOVQ leaves+32(FP), SI
	MOVQ (SI)(AX*8), DX
	BTQ  BX, DX
	JNC  sph_after_leaf
	MOVQ R14, CX
	SUBQ sPtr+56(FP), CX
	MOVQ CX, ret+72(FP)

sph_after_leaf:
	CMPQ R14, R15
	JAE  sph_done

	LEAL 1(BX), DX
	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  sph_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sph_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  sph_scan_1
sph_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  sph_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   sph_scan_8

sph_scan_1:
	CMPL SI, DI
	JGE  sph_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sph_found_word
	INCL SI
	JMP  sph_scan_1

sph_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ   $1, DI
	SHLQ   CL, DI
	PDEPQ  AX, DI, DI
	TZCNTQ DI, CX

	MOVL SI, R12
	SHLL $6, R12
	ADDL CX, R12

	SHRQ  $1, AX
	SHRQ  CL, AX
	TESTQ AX, AX
	JZ    sph_next_word

	TZCNTQ AX, R13
	LEAL   1(R12)(R13*1), R13
	JMP    sph_have_pair

sph_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), AX
	TESTQ AX, AX
	JZ    sph_next_word
	TZCNTQ AX, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13

sph_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13
	JMP  sph_char_loop

sph_avx2_notfound:
	VZEROUPPER
sph_done:
	RET

// func searchPrefixFusedSSE2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int) int
TEXT ·searchPrefixFusedSSE2BMI2Asm(SB), NOSPLIT, $0-80
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+48(FP), R12
	MOVL afterLastChild+52(FP), R13
	MOVQ sPtr+56(FP), R14
	MOVQ sLen+64(FP), R15

	MOVQ  $0, ret+72(FP)
	TESTQ R15, R15
	JZ    sps_done
	ADDQ  R14, R15 // R15 = end pointer (sPtr + sLen)

sps_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  sps_done

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  sps_multi
	CMPB (R8)(R12*1), AL
	JNE  sps_done
	MOVL R12, BX
	JMP  sps_check_leaf

sps_multi:
	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0

	LEAQ (R8)(R12*1), SI
	XORL DX, DX
	CMPL CX, $16
	JBE  sps_sse2_tail

sps_sse2_loop:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	TESTL    AX, AX
	JNZ      sps_sse2_found
	ADDL     $16, DX
	SUBL     $16, CX
	CMPL     CX, $16
	JA       sps_sse2_loop

sps_sse2_tail:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	MOVL     $1, BX
	SHLL     CL, BX
	DECL     BX
	ANDL     BX, AX
	JZ       sps_done

sps_sse2_found:
	TZCNTL AX, AX
	ADDL   DX, AX
	LEAL   (R12)(AX*1), BX

sps_check_leaf:
	MOVL BX, AX
	SHRL $6, AX
	CMPQ AX, leavesLen+40(FP)
	JGE  sps_after_leaf
	MOVQ leaves+32(FP), SI
	MOVQ (SI)(AX*8), DX
	BTQ  BX, DX
	JNC  sps_after_leaf
	MOVQ R14, CX
	SUBQ sPtr+56(FP), CX
	MOVQ CX, ret+72(FP)

sps_after_leaf:
	CMPQ R14, R15
	JAE  sps_done

	LEAL 1(BX), DX
	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  sps_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sps_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  sps_scan_1
sps_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  sps_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   sps_scan_8

sps_scan_1:
	CMPL SI, DI
	JGE  sps_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  sps_found_word
	INCL SI
	JMP  sps_scan_1

sps_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ   $1, DI
	SHLQ   CL, DI
	PDEPQ  AX, DI, DI
	TZCNTQ DI, CX

	MOVL SI, R12
	SHLL $6, R12
	ADDL CX, R12

	SHRQ  $1, AX
	SHRQ  CL, AX
	TESTQ AX, AX
	JZ    sps_next_word

	TZCNTQ AX, R13
	LEAL   1(R12)(R13*1), R13
	JMP    sps_have_pair

sps_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), AX
	TESTQ AX, AX
	JZ    sps_next_word
	TZCNTQ AX, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13

sps_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13
	JMP  sps_char_loop

sps_done:
	RET

// func searchPrefixFusedNoBMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) int
// Baseline amd64 v1 SearchPrefix (SSE2 + Broadword select64, zero BMI1/BMI2/AVX2).
TEXT ·searchPrefixFusedNoBMI2Asm(SB), NOSPLIT, $0-88
	MOVQ nodes+0(FP), R8
	MOVQ bits+8(FP), R9
	MOVQ ranks+16(FP), R10
	MOVQ sl+24(FP), R11
	MOVL firstChild+48(FP), R12
	MOVL afterLastChild+52(FP), R13
	MOVQ sPtr+56(FP), R14
	MOVQ sLen+64(FP), R15

	MOVQ  $0, ret+80(FP)
	TESTQ R15, R15
	JZ    spnb_done
	ADDQ  R14, R15 // R15 = end pointer (sPtr + sLen)

spnb_char_loop:
	MOVL R13, CX
	SUBL R12, CX
	JLE  spnb_done

	MOVBLZX (R14), AX
	INCQ    R14

	CMPL CX, $1
	JNE  spnb_multi
	CMPB (R8)(R12*1), AL
	JNE  spnb_done
	MOVL R12, BX
	JMP  spnb_check_leaf

spnb_multi:
	MOVD      AX, X0
	PUNPCKLBW X0, X0
	PUNPCKLWL X0, X0
	PSHUFD    $0, X0, X0

	LEAQ (R8)(R12*1), SI
	XORL DX, DX
	CMPL CX, $16
	JBE  spnb_sse2_tail

spnb_sse2_loop:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	TESTL    AX, AX
	JNZ      spnb_sse2_found
	ADDL     $16, DX
	SUBL     $16, CX
	CMPL     CX, $16
	JA       spnb_sse2_loop

spnb_sse2_tail:
	MOVOU    (SI)(DX*1), X1
	PCMPEQB  X0, X1
	PMOVMSKB X1, AX
	MOVL     $1, BX
	SHLL     CL, BX
	DECL     BX
	ANDL     BX, AX
	JZ       spnb_done

spnb_sse2_found:
	BSFL AX, AX
	ADDL DX, AX
	LEAL (R12)(AX*1), BX

spnb_check_leaf:
	MOVL BX, AX
	SHRL $6, AX
	CMPQ AX, leavesLen+40(FP)
	JGE  spnb_after_leaf
	MOVQ leaves+32(FP), SI
	MOVQ (SI)(AX*8), DX
	BTQ  BX, DX
	JNC  spnb_after_leaf
	MOVQ R14, CX
	SUBQ sPtr+56(FP), CX
	MOVQ CX, ret+80(FP)

spnb_after_leaf:
	CMPQ R14, R15
	JAE  spnb_done

	LEAL 1(BX), DX
	MOVL DX, AX
	SHRL $5, AX
	MOVL (R11)(AX*4), SI
	MOVL 4(R11)(AX*4), DI

	CMPL SI, DI
	JGE  spnb_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  spnb_found_word
	INCL SI

	LEAL 7(SI), CX
	CMPL CX, DI
	JGE  spnb_scan_1
spnb_scan_8:
	CMPL 32(R10)(SI*4), DX
	JGE  spnb_scan_1
	ADDL $8, SI
	LEAL 7(SI), CX
	CMPL CX, DI
	JL   spnb_scan_8

spnb_scan_1:
	CMPL SI, DI
	JGE  spnb_found_word
	CMPL 4(R10)(SI*4), DX
	JGE  spnb_found_word
	INCL SI
	JMP  spnb_scan_1

spnb_found_word:
	MOVQ (R9)(SI*8), AX
	MOVL DX, CX
	SUBL (R10)(SI*4), CX
	DECL CX

	MOVQ AX, R12

	MOVQ $0xaaaaaaaaaaaaaaaa, DI
	ANDQ AX, DI
	SHRQ $1, DI
	SUBQ DI, AX

	MOVQ $0x3333333333333333, DI
	MOVQ AX, DX
	SHRQ $2, DX
	ANDQ DI, AX
	ANDQ DI, DX
	ADDQ DX, AX

	MOVQ  AX, DX
	SHRQ  $4, DX
	ADDQ  DX, AX
	MOVQ  $0x0f0f0f0f0f0f0f0f, DI
	ANDQ  DI, AX
	MOVQ  $0x0101010101010101, R13
	IMULQ R13, AX

	MOVQ  CX, DX
	IMULQ R13, DX
	MOVQ  $0x8080808080808080, DI
	ORQ   DI, DX
	SUBQ  AX, DX
	ANDQ  DI, DX
	SHRQ  $7, DX
	IMULQ R13, DX
	SHRQ  $56, DX

	MOVQ CX, R13
	LEAL (DX*8), CX

	SHLQ    $8, AX
	SHRQ    CL, AX
	MOVBLZX AL, AX
	SUBL    AX, R13

	MOVQ    R12, AX
	SHRQ    CL, AX
	MOVBLZX AL, AX

	SHLL    $8, R13
	ORL     AX, R13
	MOVQ    precompPtr+72(FP), DI
	MOVBLZX (DI)(R13*1), AX
	ADDL    CX, AX

	MOVL SI, DX
	SHLL $6, DX
	ADDL AX, DX

	MOVL  AX, CX
	SHRQ  $1, R12
	SHRQ  CL, R12
	TESTQ R12, R12
	JZ    spnb_next_word

	BSFQ R12, R13
	LEAL 1(DX)(R13*1), R13
	MOVL DX, R12
	JMP  spnb_have_pair

spnb_next_word:
	INCL  SI
	MOVQ  (R9)(SI*8), R12
	TESTQ R12, R12
	JZ    spnb_next_word
	BSFQ  R12, R13
	MOVL  SI, AX
	SHLL  $6, AX
	ADDL  AX, R13
	MOVL  DX, R12

spnb_have_pair:
	SUBL BX, R12
	SUBL BX, R13
	DECL R13
	JMP  spnb_char_loop

spnb_done:
	RET
