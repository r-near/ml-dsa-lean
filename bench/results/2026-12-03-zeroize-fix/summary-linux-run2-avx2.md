
#### old-avx2 (A) vs new-avx2 (B), at avx2r-pad0, avx2r-pad2752; control (aws-lc-rs |change|, max) 0.2% / 0.4%

| set | operation | A µs | B µs | change at avx2r-pad0 / avx2r-pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 63.2 | 63.2 | +0.1% / -0.2% | 1.9% | ~ |
| 44 | pk_from_sk | 54.8 | 54.0 | -1.5% / -1.3% | 2.4% | ~ |
| 44 | sign (deterministic) | 223.9 | 223.7 | -0.1% / -0.3% | 1.8% | ~ |
| 44 | sign (hedged) | 212.1 | 212.2 | +0.0% / -0.1% | 1.0% | ~ |
| 44 | verify | 25.7 | 25.7 | -0.0% / -0.2% | 3.0% | ~ |
| 44 | verifying_key | 16.4 | 16.3 | -0.4% / -0.2% | 3.2% | ~ |
| 44 | prepared verify | 9.5 | 9.5 | +0.1% / -0.2% | 3.9% | ~ |
| 44 | keygen (aws-lc-rs) | 24.3 | 24.3 | +0.0% / -0.1% | 0.7% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.6 | 22.7 | +0.2% / -0.1% | 4.9% | (control) |
| 65 | keygen | 139.8 | 139.8 | -0.0% / -0.1% | 49.1% | ~ |
| 65 | pk_from_sk | 95.5 | 94.5 | -1.1% / -0.9% | 3.7% | ~ |
| 65 | sign (deterministic) | 358.1 | 358.3 | +0.1% / -0.3% | 45.1% | ~ |
| 65 | sign (hedged) | 348.4 | 349.3 | +0.3% / -0.1% | 51.7% | ~ |
| 65 | verify | 38.7 | 38.3 | -1.0% / -0.2% | 38.9% | ~ |
| 65 | verifying_key | 27.8 | 27.9 | +0.2% / +0.2% | 38.1% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | +0.0% / +0.5% | 49.9% | ~ |
| 65 | keygen (aws-lc-rs) | 41.9 | 41.9 | +0.1% / -0.2% | 53.4% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.2 | 37.1 | -0.1% / -0.4% | 3.4% | (control) |
| 87 | keygen | 181.0 | 180.9 | -0.0% / -0.1% | 3.3% | ~ |
| 87 | pk_from_sk | 160.9 | 161.0 | +0.0% / +0.1% | 2.8% | ~ |
| 87 | sign (deterministic) | 447.5 | 447.2 | -0.1% / +0.1% | 38.4% | ~ |
| 87 | sign (hedged) | 404.9 | 405.0 | +0.0% / +0.1% | 0.9% | ~ |
| 87 | verify | 60.5 | 60.4 | -0.1% / +0.2% | 0.6% | ~ |
| 87 | verifying_key | 46.4 | 46.3 | -0.0% / -0.1% | 3.3% | ~ |
| 87 | prepared verify | 14.9 | 14.9 | +0.2% / -0.0% | 0.7% | ~ |
| 87 | keygen (aws-lc-rs) | 64.1 | 64.1 | -0.1% / -0.1% | 28.1% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.2 | 57.2 | -0.0% / +0.1% | 0.7% | (control) |

#### old-avx2-z (A) vs new-avx2-z (B), at avx2r-pad0, avx2r-pad2752; control (aws-lc-rs |change|, max) 1.7% / 1.5%

| set | operation | A µs | B µs | change at avx2r-pad0 / avx2r-pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 68.6 | 67.8 | -1.0% / -0.2% | 1.0% | ~ |
| 44 | pk_from_sk | 58.3 | 58.8 | +1.0% / +1.0% | 0.7% | ~ |
| 44 | sign (deterministic) | 251.6 | 251.1 | -0.2% / +0.0% | 52.9% | ~ |
| 44 | sign (hedged) | 239.6 | 239.1 | -0.2% / -0.0% | 1.6% | ~ |
| 44 | verify | 25.6 | 25.6 | -0.0% / +0.1% | 0.8% | ~ |
| 44 | verifying_key | 16.4 | 16.4 | -0.1% / +0.2% | 1.3% | ~ |
| 44 | prepared verify | 9.6 | 9.5 | -0.4% / +0.1% | 1.3% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.0 | -0.9% / -0.9% | 1.0% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.6 | 22.5 | -0.8% / -1.0% | 2.1% | (control) |
| 65 | keygen | 146.7 | 142.8 | -2.6% / -3.1% | 0.6% | **faster** |
| 65 | pk_from_sk | 103.0 | 101.4 | -1.6% / -1.1% | 1.9% | ~ |
| 65 | sign (deterministic) | 396.1 | 395.9 | -0.0% / +0.1% | 0.7% | ~ |
| 65 | sign (hedged) | 385.0 | 384.6 | -0.1% / +0.1% | 0.9% | ~ |
| 65 | verify | 38.3 | 38.3 | -0.0% / +0.3% | 1.1% | ~ |
| 65 | verifying_key | 27.9 | 27.9 | -0.0% / -0.0% | 4.4% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | -0.0% / +0.0% | 2.1% | ~ |
| 65 | keygen (aws-lc-rs) | 41.7 | 41.3 | -1.0% / -1.0% | 1.1% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.8 | 36.4 | -1.2% / -1.0% | 36.3% | (control) |
| 87 | keygen | 190.8 | 191.9 | +0.6% / +1.1% | 1.1% | ~ |
| 87 | pk_from_sk | 177.2 | 174.8 | -1.4% / -1.5% | 2.3% | ~ |
| 87 | sign (deterministic) | 503.0 | 504.7 | +0.3% / +0.7% | 54.4% | ~ |
| 87 | sign (hedged) | 452.4 | 455.2 | +0.6% / +1.1% | 0.7% | ~ |
| 87 | verify | 60.6 | 60.5 | -0.2% / +0.2% | 1.1% | ~ |
| 87 | verifying_key | 46.7 | 46.5 | -0.3% / -0.1% | 30.3% | ~ |
| 87 | prepared verify | 14.8 | 14.8 | -0.2% / +0.1% | 2.4% | ~ |
| 87 | keygen (aws-lc-rs) | 64.1 | 63.3 | -1.3% / -1.2% | 44.2% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.3 | 56.4 | -1.7% / -1.5% | 1.8% | (control) |

#### new-avx2 (A) vs new-avx2-z (B), at avx2r-pad0, avx2r-pad2752; control (aws-lc-rs |change|, max) 2.0% / 1.4%

| set | operation | A µs | B µs | change at avx2r-pad0 / avx2r-pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 63.2 | 67.8 | +7.3% / +7.5% | 1.9% | **slower** |
| 44 | pk_from_sk | 54.0 | 58.8 | +9.0% / +9.7% | 2.4% | **slower** |
| 44 | sign (deterministic) | 223.7 | 251.1 | +12.3% / +9.9% | 52.9% | ~ |
| 44 | sign (hedged) | 212.2 | 239.1 | +12.7% / +10.5% | 0.7% | **slower** |
| 44 | verify | 25.7 | 25.6 | -0.2% / -0.1% | 0.6% | ~ |
| 44 | verifying_key | 16.3 | 16.4 | +0.2% / +0.6% | 1.3% | ~ |
| 44 | prepared verify | 9.5 | 9.5 | +0.1% / +0.3% | 1.3% | ~ |
| 44 | keygen (aws-lc-rs) | 24.3 | 24.0 | -1.0% / -0.9% | 0.8% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.7 | 22.5 | -0.8% / -1.2% | 2.1% | (control) |
| 65 | keygen | 139.8 | 142.8 | +2.2% / +2.1% | 0.6% | **slower** |
| 65 | pk_from_sk | 94.5 | 101.4 | +7.2% / +7.4% | 3.7% | **slower** |
| 65 | sign (deterministic) | 358.3 | 395.9 | +10.5% / +11.5% | 0.7% | **slower** |
| 65 | sign (hedged) | 349.3 | 384.6 | +10.1% / +11.2% | 51.7% | ~ |
| 65 | verify | 38.3 | 38.3 | +0.1% / +0.4% | 1.1% | ~ |
| 65 | verifying_key | 27.9 | 27.9 | +0.1% / +0.0% | 12.4% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | +0.1% / -0.9% | 1.7% | ~ |
| 65 | keygen (aws-lc-rs) | 41.9 | 41.3 | -1.4% / -0.8% | 53.4% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.1 | 36.4 | -2.0% / -1.1% | 1.1% | (control) |
| 87 | keygen | 180.9 | 191.9 | +6.1% / +6.7% | 0.6% | **slower** |
| 87 | pk_from_sk | 161.0 | 174.8 | +8.6% / +8.1% | 2.8% | **slower** |
| 87 | sign (deterministic) | 447.2 | 504.7 | +12.9% / +11.8% | 54.4% | ~ |
| 87 | sign (hedged) | 405.0 | 455.2 | +12.4% / +12.3% | 0.7% | **slower** |
| 87 | verify | 60.4 | 60.5 | +0.1% / +0.2% | 0.6% | ~ |
| 87 | verifying_key | 46.3 | 46.5 | +0.4% / +0.3% | 3.3% | ~ |
| 87 | prepared verify | 14.9 | 14.8 | -0.4% / -0.0% | 2.4% | ~ |
| 87 | keygen (aws-lc-rs) | 64.1 | 63.3 | -1.3% / -1.2% | 44.2% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.2 | 56.4 | -1.4% / -1.4% | 0.7% | (control) |
