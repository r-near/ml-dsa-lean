# Paired clean passes pooled over all paddings and runs (paired.py)

#### old-def (A) vs new-def (B), paired clean passes pooled over pad0, pad672, pad2752, r2pad0, r2pad672, r2pad2752

| set | operation | impl | pairs | B faster in | median | p10 .. p90 |
|---|---|---|---|---|---|---|
| 44 | verify | ours | 26 | 25 | -0.6% | -5.8% .. -0.3% |
| 44 | verifying_key | ours+verifying-key | 27 | 16 | -0.0% | -14.6% .. +0.3% |
| 44 | prepared verify | ours+prepared-vk | 30 | 28 | -1.8% | -14.9% .. -1.6% |
| 44 | keygen | aws-lc-rs | 23 | 3 | +1.2% | -11.8% .. +1.4% |
| 44 | verify | aws-lc-rs | 22 | 5 | +0.9% | -26.0% .. +2.0% |
| 65 | verify | ours | 32 | 30 | -0.8% | -9.4% .. -0.4% |
| 65 | verifying_key | ours+verifying-key | 30 | 21 | -0.1% | -5.7% .. +0.2% |
| 65 | prepared verify | ours+prepared-vk | 32 | 31 | -2.4% | -14.9% .. -1.9% |
| 65 | keygen | aws-lc-rs | 24 | 3 | +0.9% | -0.0% .. +1.2% |
| 65 | verify | aws-lc-rs | 23 | 4 | +1.2% | -17.2% .. +1.8% |
| 87 | verify | ours | 30 | 27 | -0.5% | -2.8% .. -0.2% |
| 87 | verifying_key | ours+verifying-key | 30 | 15 | -0.0% | -0.9% .. +0.3% |
| 87 | prepared verify | ours+prepared-vk | 32 | 31 | -2.3% | -4.2% .. -2.1% |
| 87 | keygen | aws-lc-rs | 24 | 2 | +1.4% | +1.0% .. +1.6% |
| 87 | verify | aws-lc-rs | 27 | 3 | +1.6% | -6.2% .. +1.9% |

#### old-nc (A) vs new-nc (B), paired clean passes pooled over pad0, pad672, pad2752, r2pad0, r2pad672, r2pad2752, r3pad0, r3pad672, r3pad2752

| set | operation | impl | pairs | B faster in | median | p10 .. p90 |
|---|---|---|---|---|---|---|
| 44 | verify | ours | 44 | 42 | -0.8% | -1.1% .. -0.4% |
| 44 | verifying_key | ours+verifying-key | 38 | 20 | -0.0% | -0.3% .. +0.6% |
| 44 | prepared verify | ours+prepared-vk | 42 | 41 | -2.2% | -2.8% .. -1.8% |
| 44 | keygen | aws-lc-rs | 45 | 30 | -0.1% | -0.4% .. +0.3% |
| 44 | verify | aws-lc-rs | 41 | 21 | -0.1% | -0.7% .. +1.0% |
| 65 | verify | ours | 38 | 37 | -0.8% | -1.2% .. -0.5% |
| 65 | verifying_key | ours+verifying-key | 39 | 17 | +0.0% | -0.4% .. +0.4% |
| 65 | prepared verify | ours+prepared-vk | 42 | 42 | -2.9% | -3.7% .. -2.3% |
| 65 | keygen | aws-lc-rs | 40 | 17 | +0.1% | -0.8% .. +0.7% |
| 65 | verify | aws-lc-rs | 41 | 39 | -0.5% | -0.8% .. -0.1% |
| 87 | verify | ours | 46 | 41 | -0.5% | -0.7% .. +0.0% |
| 87 | verifying_key | ours+verifying-key | 50 | 31 | -0.1% | -1.7% .. +1.0% |
| 87 | prepared verify | ours+prepared-vk | 46 | 43 | -2.3% | -2.8% .. -1.6% |
| 87 | keygen | aws-lc-rs | 41 | 27 | -0.1% | -0.4% .. +0.3% |
| 87 | verify | aws-lc-rs | 40 | 18 | +0.0% | -0.2% .. +0.5% |

#### old-avx2 (A) vs new-avx2 (B), paired clean passes pooled over pad0, pad672, pad2752, r2pad0, r2pad672, r2pad2752, r3pad0, r3pad672, r3pad2752

| set | operation | impl | pairs | B faster in | median | p10 .. p90 |
|---|---|---|---|---|---|---|
| 44 | verify | ours | 41 | 40 | -0.6% | -1.0% .. -0.2% |
| 44 | verifying_key | ours+verifying-key | 35 | 23 | -0.0% | -1.6% .. +0.2% |
| 44 | prepared verify | ours+prepared-vk | 41 | 40 | -1.6% | -2.7% .. -1.2% |
| 44 | keygen | aws-lc-rs | 41 | 40 | -0.9% | -1.2% .. -0.6% |
| 44 | verify | aws-lc-rs | 42 | 37 | -1.1% | -1.8% .. +0.1% |
| 65 | verify | ours | 35 | 30 | -0.6% | -2.2% .. +0.1% |
| 65 | verifying_key | ours+verifying-key | 46 | 21 | +0.0% | -0.4% .. +1.5% |
| 65 | prepared verify | ours+prepared-vk | 36 | 33 | -1.8% | -2.4% .. -0.3% |
| 65 | keygen | aws-lc-rs | 34 | 31 | -1.3% | -1.8% .. -0.6% |
| 65 | verify | aws-lc-rs | 40 | 36 | -1.2% | -1.6% .. -0.4% |
| 87 | verify | ours | 46 | 40 | -0.5% | -1.1% .. +0.1% |
| 87 | verifying_key | ours+verifying-key | 40 | 16 | +0.1% | -2.8% .. +2.6% |
| 87 | prepared verify | ours+prepared-vk | 36 | 34 | -1.8% | -2.2% .. -0.8% |
| 87 | keygen | aws-lc-rs | 38 | 35 | -1.5% | -1.8% .. -0.6% |
| 87 | verify | aws-lc-rs | 41 | 39 | -1.5% | -2.0% .. -1.2% |

#### old-mac (A) vs new-mac (B), paired clean passes pooled over mac, mac2, mac3

| set | operation | impl | pairs | B faster in | median | p10 .. p90 |
|---|---|---|---|---|---|---|
| 44 | verify | ours | 11 | 11 | -1.1% | -2.3% .. -0.6% |
| 44 | verifying_key | ours+verifying-key | 16 | 8 | -0.0% | -1.2% .. +0.3% |
| 44 | prepared verify | ours+prepared-vk | 15 | 15 | -2.9% | -3.2% .. -2.4% |
| 44 | keygen | aws-lc-rs | 9 | 5 | -0.0% | -1.6% .. +0.6% |
| 44 | verify | aws-lc-rs | 10 | 8 | -0.1% | -0.6% .. +0.0% |
| 65 | verify | ours | 12 | 12 | -1.3% | -1.5% .. -0.6% |
| 65 | verifying_key | ours+verifying-key | 11 | 5 | +0.0% | -0.3% .. +1.0% |
| 65 | prepared verify | ours+prepared-vk | 15 | 15 | -3.7% | -4.7% .. -3.1% |
| 65 | keygen | aws-lc-rs | 15 | 12 | -0.2% | -0.6% .. +0.1% |
| 65 | verify | aws-lc-rs | 9 | 9 | -0.3% | -1.3% .. -0.1% |
| 87 | verify | ours | 14 | 12 | -1.0% | -1.8% .. +0.4% |
| 87 | verifying_key | ours+verifying-key | 10 | 5 | +0.1% | -0.2% .. +1.4% |
| 87 | prepared verify | ours+prepared-vk | 12 | 12 | -3.2% | -4.5% .. -2.0% |
| 87 | keygen | aws-lc-rs | 14 | 6 | +0.0% | -0.2% .. +0.7% |
| 87 | verify | aws-lc-rs | 9 | 3 | +0.2% | -1.4% .. +1.8% |
