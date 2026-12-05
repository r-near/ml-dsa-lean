vbroadcastss	-0x5a612b(%rip), %xmm2 # 0x2cf24 <anon.ce9b8c771823a7983da3623bd2280b81.25.llvm.13893976741155809828+0xbc>
vbroadcastss	-0x5a607c(%rip), %xmm3 # 0x2cfdc <anon.ce9b8c771823a7983da3623bd2280b81.25.llvm.13893976741155809828+0x174>
nopl	(%rax,%rax)
vmovdqu	-0x100(%rdi,%rax,4), %xmm4
vmovdqu	(%rdi,%rax,4), %xmm5
vpshufd	$0xf5, %xmm5, %xmm6     # xmm6 = xmm5[1,1,3,3]
vpmuludq	%xmm2, %xmm6, %xmm6
vpmuludq	%xmm2, %xmm5, %xmm7
vpshufd	$0xf5, %xmm7, %xmm7     # xmm7 = xmm7[1,1,3,3]
vpblendw	$0xcc, %xmm6, %xmm7, %xmm6 # xmm6 = xmm7[0,1],xmm6[2,3],xmm7[4,5],xmm6[6,7]
vpmulld	%xmm3, %xmm5, %xmm5
vpmulld	%xmm13, %xmm6, %xmm6
vpaddd	%xmm5, %xmm6, %xmm5
vpmaxud	%xmm14, %xmm5, %xmm6
vpcmpeqd	%xmm6, %xmm5, %xmm6
vpand	%xmm6, %xmm13, %xmm6
vpaddd	%xmm5, %xmm6, %xmm5
vpsubd	%xmm5, %xmm4, %xmm6
vpaddd	%xmm6, %xmm14, %xmm6
vpmaxud	%xmm14, %xmm6, %xmm7
vpcmpeqd	%xmm7, %xmm6, %xmm7
vpand	%xmm7, %xmm13, %xmm7
vpaddd	%xmm6, %xmm7, %xmm6
vmovdqu	%xmm6, (%rdi,%rax,4)
vpaddd	%xmm4, %xmm5, %xmm4
vpmaxud	%xmm14, %xmm4, %xmm5
vpcmpeqd	%xmm5, %xmm4, %xmm5
vpand	%xmm5, %xmm13, %xmm5
vpaddd	%xmm4, %xmm5, %xmm4
vmovdqu	%xmm4, -0x100(%rdi,%rax,4)
addq	$0x4, %rax
