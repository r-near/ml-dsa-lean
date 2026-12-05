movdqa	-0x593c0a(%rip), %xmm3  # 0x2ddb0 <writev+0x2ddb0>
nopw	(%rax,%rax)
movdqu	-0x100(%rdi,%rax,4), %xmm4
movdqu	(%rdi,%rax,4), %xmm5
pshufd	$0xf5, %xmm5, %xmm6     # xmm6 = xmm5[1,1,3,3]
pmuludq	%xmm2, %xmm6
movdqa	%xmm5, %xmm7
pmuludq	%xmm2, %xmm7
pshufd	$0xf5, %xmm7, %xmm7     # xmm7 = xmm7[1,1,3,3]
pblendw	$0xcc, %xmm6, %xmm7     # xmm7 = xmm7[0,1],xmm6[2,3],xmm7[4,5],xmm6[6,7]
pmulld	%xmm3, %xmm5
pmulld	%xmm0, %xmm7
paddd	%xmm5, %xmm7
movdqa	%xmm7, %xmm5
pmaxud	%xmm1, %xmm5
pcmpeqd	%xmm7, %xmm5
pand	%xmm0, %xmm5
paddd	%xmm7, %xmm5
movdqa	%xmm4, %xmm6
psubd	%xmm5, %xmm6
paddd	%xmm1, %xmm6
movdqa	%xmm6, %xmm7
pmaxud	%xmm1, %xmm7
pcmpeqd	%xmm6, %xmm7
pand	%xmm0, %xmm7
paddd	%xmm6, %xmm7
movdqu	%xmm7, (%rdi,%rax,4)
paddd	%xmm4, %xmm5
movdqa	%xmm5, %xmm4
pmaxud	%xmm1, %xmm4
pcmpeqd	%xmm5, %xmm4
