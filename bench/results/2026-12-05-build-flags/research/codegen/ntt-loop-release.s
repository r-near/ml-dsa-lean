punpckldq	%xmm11, %xmm8   # xmm8 = xmm8[0],xmm11[0],xmm8[1],xmm11[1]
pmuludq	%xmm5, %xmm7
pshufd	$0xe8, %xmm7, %xmm7     # xmm7 = xmm7[0,2,2,3]
pmuludq	%xmm5, %xmm9
pshufd	$0xe8, %xmm9, %xmm9     # xmm9 = xmm9[0,2,2,3]
punpckldq	%xmm9, %xmm7    # xmm7 = xmm7[0],xmm9[0],xmm7[1],xmm9[1]
pmuludq	%xmm0, %xmm8
pshufd	$0xe8, %xmm8, %xmm8     # xmm8 = xmm8[0,2,2,3]
pshufd	$0xf5, %xmm10, %xmm9    # xmm9 = xmm10[1,1,3,3]
pmuludq	%xmm0, %xmm9
pshufd	$0xe8, %xmm9, %xmm9     # xmm9 = xmm9[0,2,2,3]
punpckldq	%xmm9, %xmm8    # xmm8 = xmm8[0],xmm9[0],xmm8[1],xmm9[1]
paddd	%xmm7, %xmm8
movdqa	%xmm8, %xmm7
pxor	%xmm1, %xmm7
movdqa	%xmm2, %xmm9
pcmpgtd	%xmm7, %xmm9
pandn	%xmm0, %xmm9
paddd	%xmm8, %xmm9
movdqa	%xmm6, %xmm7
psubd	%xmm9, %xmm7
paddd	%xmm3, %xmm7
movdqa	%xmm7, %xmm8
pxor	%xmm1, %xmm8
movdqa	%xmm2, %xmm10
pcmpgtd	%xmm8, %xmm10
pandn	%xmm0, %xmm10
paddd	%xmm7, %xmm10
movdqu	%xmm10, (%rdi,%rax,4)
paddd	%xmm6, %xmm9
movdqa	%xmm9, %xmm6
pxor	%xmm1, %xmm6
movdqa	%xmm2, %xmm7
