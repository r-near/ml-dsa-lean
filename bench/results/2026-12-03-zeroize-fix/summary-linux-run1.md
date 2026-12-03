
#### old-nc (A) vs new-nc (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 0.1% / 0.6% / 0.4%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 67.7 | 67.8 | +0.2% / -0.0% / +0.2% | 0.8% | ~ |
| 44 | pk_from_sk | 58.8 | 58.8 | +0.1% / +0.1% / -0.2% | 0.4% | ~ |
| 44 | sign (deterministic) | 260.0 | 260.4 | +0.2% / -0.0% / +0.3% | 0.6% | ~ |
| 44 | sign (hedged) | 248.2 | 248.0 | -0.1% / -0.2% / +0.3% | 0.6% | ~ |
| 44 | verify | 38.8 | 38.8 | -0.0% / -0.2% / +0.0% | 0.5% | ~ |
| 44 | verifying_key | 26.6 | 26.6 | -0.1% / +0.0% / -0.2% | 1.2% | ~ |
| 44 | prepared verify | 12.3 | 12.3 | -0.1% / -0.4% / +0.2% | 1.4% | ~ |
| 44 | keygen (aws-lc-rs) | 24.4 | 24.4 | -0.0% / -0.0% / -0.0% | 0.8% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 23.2 | 23.2 | +0.1% / -0.6% / +0.1% | 1.2% | (control) |
| 65 | keygen | 145.5 | 145.3 | -0.1% / -0.1% / +0.0% | 0.6% | ~ |
| 65 | pk_from_sk | 104.8 | 103.3 | -1.5% / -1.5% / -1.4% | 1.5% | **faster** |
| 65 | sign (deterministic) | 412.5 | 413.3 | +0.2% / -0.1% / +0.0% | 0.9% | ~ |
| 65 | sign (hedged) | 401.7 | 401.4 | -0.1% / -0.1% / -0.0% | 1.1% | ~ |
| 65 | verify | 58.1 | 58.1 | -0.0% / -0.1% / +0.1% | 0.9% | ~ |
| 65 | verifying_key | 43.9 | 43.9 | +0.0% / -0.2% / +0.0% | 1.8% | ~ |
| 65 | prepared verify | 14.9 | 14.9 | +0.1% / -0.1% / -0.2% | 1.1% | ~ |
| 65 | keygen (aws-lc-rs) | 41.7 | 41.8 | +0.1% / -0.1% / -0.0% | 1.4% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.4 | 37.4 | +0.0% / -0.1% / -0.4% | 1.1% | (control) |
| 87 | keygen | 191.8 | 191.7 | -0.1% / -0.1% / -0.2% | 0.8% | ~ |
| 87 | pk_from_sk | 174.3 | 177.4 | +1.8% / +2.1% / +2.3% | 0.8% | **slower** |
| 87 | sign (deterministic) | 522.8 | 523.1 | +0.1% / -0.0% / +0.1% | 0.6% | ~ |
| 87 | sign (hedged) | 473.4 | 473.4 | -0.0% / -0.1% / +0.1% | 0.5% | ~ |
| 87 | verify | 95.5 | 95.5 | -0.0% / +0.1% / -0.1% | 0.7% | ~ |
| 87 | verifying_key | 76.1 | 76.0 | -0.2% / -0.2% / +0.0% | 1.7% | ~ |
| 87 | prepared verify | 20.2 | 20.2 | +0.1% / +0.0% / -0.1% | 0.9% | ~ |
| 87 | keygen (aws-lc-rs) | 65.6 | 65.6 | -0.1% / -0.0% / +0.1% | 0.7% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.9 | 57.8 | -0.1% / +0.2% / +0.1% | 0.6% | (control) |

#### old-avx2 (A) vs new-avx2 (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 0.1% / 0.5% / 0.2%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 63.1 | 63.1 | +0.0% / +0.0% / +0.0% | 1.2% | ~ |
| 44 | pk_from_sk | 54.8 | 53.9 | -1.7% / -1.3% / -1.2% | 0.5% | **faster** |
| 44 | sign (deterministic) | 223.5 | 223.3 | -0.1% / +0.1% / -0.3% | 1.2% | ~ |
| 44 | sign (hedged) | 212.3 | 211.8 | -0.2% / -0.1% / -0.2% | 45.2% | ~ |
| 44 | verify | 25.7 | 25.6 | -0.1% / -0.1% / -0.2% | 3.0% | ~ |
| 44 | verifying_key | 16.4 | 16.4 | +0.1% / +0.0% / +0.3% | 44.6% | ~ |
| 44 | prepared verify | 9.5 | 9.5 | -0.4% / -0.7% / -0.7% | 3.0% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.2 | +0.1% / -0.0% / -0.0% | 0.3% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.7 | 22.6 | -0.1% / -0.5% / +0.1% | 49.0% | (control) |
| 65 | keygen | 139.6 | 139.6 | +0.0% / +0.0% / +0.1% | 56.2% | ~ |
| 65 | pk_from_sk | 95.2 | 94.8 | -0.5% / -0.8% / -0.1% | 69.8% | ~ |
| 65 | sign (deterministic) | 358.3 | 358.1 | -0.0% / -0.1% / -0.1% | 0.8% | ~ |
| 65 | sign (hedged) | 348.6 | 348.4 | -0.1% / -0.0% / +0.0% | 23.1% | ~ |
| 65 | verify | 38.2 | 38.2 | -0.2% / +0.0% / +0.0% | 1.0% | ~ |
| 65 | verifying_key | 27.8 | 27.9 | +0.2% / +0.5% / +0.2% | 41.0% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | -0.3% / -0.2% / -0.0% | 1.0% | ~ |
| 65 | keygen (aws-lc-rs) | 41.8 | 41.8 | +0.1% / -0.1% / -0.2% | 56.4% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.1 | 37.1 | +0.0% / -0.0% / -0.1% | 0.9% | (control) |
| 87 | keygen | 180.9 | 180.9 | +0.0% / +0.1% / -0.0% | 66.1% | ~ |
| 87 | pk_from_sk | 160.8 | 160.8 | -0.0% / -0.2% / +0.0% | 69.8% | ~ |
| 87 | sign (deterministic) | 447.0 | 446.8 | -0.0% / +0.1% / -0.1% | 0.9% | ~ |
| 87 | sign (hedged) | 404.6 | 404.7 | +0.0% / +0.1% / -0.3% | 52.0% | ~ |
| 87 | verify | 60.4 | 60.4 | -0.1% / -0.2% / +0.0% | 0.6% | ~ |
| 87 | verifying_key | 46.4 | 46.3 | -0.2% / -0.2% / -0.2% | 3.1% | ~ |
| 87 | prepared verify | 14.9 | 14.9 | -0.0% / +0.2% / -0.0% | 0.9% | ~ |
| 87 | keygen (aws-lc-rs) | 64.0 | 64.0 | +0.0% / -0.1% / +0.0% | 45.5% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.2 | 57.2 | +0.0% / -0.0% / -0.1% | 0.4% | (control) |

#### old-nc-z (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 0.7% / 0.7% / 0.5%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 70.8 | 70.9 | +0.1% / +0.1% / +0.1% | 0.5% | ~ |
| 44 | pk_from_sk | 63.0 | 63.8 | +1.4% / +0.1% / +0.5% | 1.0% | ~ |
| 44 | sign (deterministic) | 287.6 | 287.1 | -0.2% / -0.2% / +0.1% | 3.4% | ~ |
| 44 | sign (hedged) | 273.5 | 273.3 | -0.1% / -0.2% / +0.1% | 2.4% | ~ |
| 44 | verify | 38.9 | 38.8 | -0.2% / -0.0% / +0.1% | 0.8% | ~ |
| 44 | verifying_key | 26.6 | 26.6 | -0.0% / -0.1% / -0.0% | 0.6% | ~ |
| 44 | prepared verify | 12.3 | 12.2 | -0.2% / -0.3% / -0.2% | 0.8% | ~ |
| 44 | keygen (aws-lc-rs) | 24.5 | 24.3 | -0.5% / -0.6% / -0.1% | 0.7% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 23.2 | 23.1 | -0.6% / -0.7% / -0.5% | 1.6% | (control) |
| 65 | keygen | 150.1 | 149.6 | -0.3% / +0.1% / +0.2% | 0.7% | ~ |
| 65 | pk_from_sk | 108.3 | 108.9 | +0.6% / +0.5% / -0.5% | 0.5% | ~ |
| 65 | sign (deterministic) | 454.0 | 454.3 | +0.1% / -0.1% / +0.0% | 0.6% | ~ |
| 65 | sign (hedged) | 441.1 | 440.9 | -0.1% / -0.1% / -0.1% | 0.7% | ~ |
| 65 | verify | 58.2 | 58.2 | -0.0% / +0.0% / -0.2% | 0.9% | ~ |
| 65 | verifying_key | 43.9 | 43.8 | -0.2% / -0.0% / -0.1% | 1.3% | ~ |
| 65 | prepared verify | 14.9 | 14.9 | -0.2% / -0.2% / -0.4% | 1.4% | ~ |
| 65 | keygen (aws-lc-rs) | 41.8 | 41.7 | -0.3% / -0.1% / -0.0% | 0.8% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.5 | 37.4 | -0.1% / -0.2% / -0.2% | 0.7% | (control) |
| 87 | keygen | 200.0 | 198.2 | -0.9% / -0.3% / -0.7% | 0.7% | ~ |
| 87 | pk_from_sk | 183.3 | 185.1 | +1.0% / +1.2% / +1.1% | 0.5% | **slower** |
| 87 | sign (deterministic) | 571.1 | 570.2 | -0.2% / -0.1% / -0.0% | 0.4% | ~ |
| 87 | sign (hedged) | 520.5 | 515.2 | -1.0% / +0.1% / -0.1% | 0.6% | ~ |
| 87 | verify | 95.7 | 95.5 | -0.2% / -0.0% / +0.0% | 0.4% | ~ |
| 87 | verifying_key | 76.0 | 76.0 | +0.0% / -0.0% / +0.0% | 1.5% | ~ |
| 87 | prepared verify | 20.2 | 20.2 | -0.1% / -0.0% / -0.1% | 0.6% | ~ |
| 87 | keygen (aws-lc-rs) | 65.9 | 65.5 | -0.6% / -0.4% / -0.3% | 0.6% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.9 | 57.5 | -0.7% / -0.3% / -0.4% | 0.4% | (control) |

#### old-avx2-z (A) vs new-avx2-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 1.3% / 1.3% / 1.4%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 68.5 | 67.9 | -0.9% / -1.1% / -0.2% | 0.4% | ~ |
| 44 | pk_from_sk | 58.1 | 58.9 | +1.4% / +1.6% / +1.0% | 60.8% | ~ |
| 44 | sign (deterministic) | 250.8 | 250.9 | +0.0% / +0.0% / +0.0% | 1.5% | ~ |
| 44 | sign (hedged) | 239.0 | 239.1 | +0.0% / +0.3% / -0.0% | 44.5% | ~ |
| 44 | verify | 25.6 | 25.6 | -0.0% / +0.1% / +0.1% | 38.5% | ~ |
| 44 | verifying_key | 16.4 | 16.4 | -0.0% / +0.9% / +0.2% | 34.6% | ~ |
| 44 | prepared verify | 9.5 | 9.5 | -0.3% / +0.5% / -0.1% | 44.4% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.0 | -0.8% / -0.8% / -0.9% | 43.4% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.7 | 22.5 | -0.9% / -0.9% / -0.2% | 42.2% | (control) |
| 65 | keygen | 146.6 | 142.8 | -2.6% / -2.5% / -3.0% | 46.5% | ~ |
| 65 | pk_from_sk | 103.0 | 101.3 | -1.6% / -0.9% / -0.3% | 1.8% | ~ |
| 65 | sign (deterministic) | 394.9 | 395.6 | +0.2% / -0.4% / +0.1% | 46.3% | ~ |
| 65 | sign (hedged) | 383.9 | 384.4 | +0.1% / -0.4% / +0.2% | 48.1% | ~ |
| 65 | verify | 38.4 | 38.3 | -0.2% / +0.1% / +0.2% | 40.2% | ~ |
| 65 | verifying_key | 27.8 | 27.9 | +0.1% / -0.1% / +0.2% | 37.2% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | -0.0% / +0.2% / +0.4% | 46.9% | ~ |
| 65 | keygen (aws-lc-rs) | 41.7 | 41.3 | -0.9% / -0.9% / -1.2% | 45.0% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.7 | 36.3 | -1.0% / -1.1% / -0.6% | 40.5% | (control) |
| 87 | keygen | 190.4 | 192.2 | +1.0% / +0.7% / +1.4% | 58.5% | ~ |
| 87 | pk_from_sk | 177.1 | 174.4 | -1.5% / -1.4% / -1.6% | 45.6% | ~ |
| 87 | sign (deterministic) | 501.8 | 504.2 | +0.5% / +0.1% / +0.8% | 48.9% | ~ |
| 87 | sign (hedged) | 451.2 | 454.7 | +0.8% / +0.5% / +1.0% | 50.2% | ~ |
| 87 | verify | 60.6 | 60.4 | -0.3% / -0.1% / -0.2% | 0.5% | ~ |
| 87 | verifying_key | 46.4 | 46.4 | +0.0% / +0.0% / +0.1% | 35.9% | ~ |
| 87 | prepared verify | 14.8 | 14.8 | +0.1% / -0.0% / -0.1% | 45.2% | ~ |
| 87 | keygen (aws-lc-rs) | 64.0 | 63.2 | -1.3% / -1.3% / -1.3% | 27.9% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.1 | 56.4 | -1.3% / -1.2% / -1.4% | 35.9% | (control) |

#### new-nc (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 0.6% / 0.7% / 0.6%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 67.8 | 70.9 | +4.4% / +4.1% / +4.8% | 0.8% | **slower** |
| 44 | pk_from_sk | 58.8 | 63.8 | +8.5% / +8.1% / +8.6% | 1.0% | **slower** |
| 44 | sign (deterministic) | 260.4 | 287.1 | +10.2% / +11.2% / +8.8% | 0.5% | **slower** |
| 44 | sign (hedged) | 248.0 | 273.3 | +10.2% / +10.7% / +8.8% | 2.4% | **slower** |
| 44 | verify | 38.8 | 38.8 | -0.0% / +0.1% / +0.1% | 0.8% | ~ |
| 44 | verifying_key | 26.6 | 26.6 | +0.0% / +0.3% / -0.3% | 1.2% | ~ |
| 44 | prepared verify | 12.3 | 12.2 | -0.4% / -0.1% / -0.1% | 1.0% | ~ |
| 44 | keygen (aws-lc-rs) | 24.4 | 24.3 | -0.4% / -0.2% / -0.1% | 0.8% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 23.2 | 23.1 | -0.6% / -0.7% / -0.6% | 1.2% | (control) |
| 65 | keygen | 145.3 | 149.6 | +2.9% / +3.1% / +3.2% | 0.7% | **slower** |
| 65 | pk_from_sk | 103.3 | 108.9 | +5.5% / +6.1% / +6.7% | 1.5% | **slower** |
| 65 | sign (deterministic) | 413.3 | 454.3 | +9.9% / +9.0% / +10.0% | 0.7% | **slower** |
| 65 | sign (hedged) | 401.4 | 440.9 | +9.8% / +9.0% / +9.7% | 0.8% | **slower** |
| 65 | verify | 58.1 | 58.2 | +0.3% / +0.0% / -0.0% | 0.9% | ~ |
| 65 | verifying_key | 43.9 | 43.8 | -0.2% / +0.5% / -0.2% | 1.8% | ~ |
| 65 | prepared verify | 14.9 | 14.9 | -0.3% / -0.1% / -0.5% | 1.4% | ~ |
| 65 | keygen (aws-lc-rs) | 41.8 | 41.7 | -0.2% / -0.6% / +0.2% | 0.9% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.4 | 37.4 | +0.1% / -0.1% / -0.2% | 0.4% | (control) |
| 87 | keygen | 191.7 | 198.2 | +3.4% / +3.3% / +2.9% | 0.5% | **slower** |
| 87 | pk_from_sk | 177.4 | 185.1 | +4.3% / +4.0% / +4.2% | 0.5% | **slower** |
| 87 | sign (deterministic) | 523.1 | 570.2 | +9.0% / +8.8% / +8.9% | 0.6% | **slower** |
| 87 | sign (hedged) | 473.4 | 515.2 | +8.8% / +8.7% / +8.8% | 0.4% | **slower** |
| 87 | verify | 95.5 | 95.5 | +0.0% / -0.1% / +0.1% | 0.4% | ~ |
| 87 | verifying_key | 76.0 | 76.0 | +0.0% / -0.1% / -0.1% | 1.7% | ~ |
| 87 | prepared verify | 20.2 | 20.2 | -0.3% / +0.2% / -0.8% | 0.9% | ~ |
| 87 | keygen (aws-lc-rs) | 65.6 | 65.5 | -0.2% / -0.2% / -0.4% | 0.7% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.8 | 57.5 | -0.6% / -0.4% / -0.4% | 0.6% | (control) |

#### new-avx2 (A) vs new-avx2-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 2.0% / 1.2% / 1.4%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 63.1 | 67.9 | +7.6% / +7.3% / +7.4% | 0.5% | **slower** |
| 44 | pk_from_sk | 53.9 | 58.9 | +9.2% / +10.3% / +9.5% | 0.3% | **slower** |
| 44 | sign (deterministic) | 223.3 | 250.9 | +12.4% / +11.7% / +9.9% | 0.8% | **slower** |
| 44 | sign (hedged) | 211.8 | 239.1 | +12.9% / +13.4% / +10.6% | 1.4% | **slower** |
| 44 | verify | 25.6 | 25.6 | -0.0% / +0.4% / +0.1% | 38.5% | ~ |
| 44 | verifying_key | 16.4 | 16.4 | -0.1% / +0.7% / -0.1% | 44.6% | ~ |
| 44 | prepared verify | 9.5 | 9.5 | +0.1% / +0.9% / +0.7% | 44.4% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.0 | -0.7% / -0.7% / -0.8% | 0.3% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.6 | 22.5 | -0.7% / -0.8% / -0.3% | 49.0% | (control) |
| 65 | keygen | 139.6 | 142.8 | +2.2% / +2.2% / +2.1% | 56.2% | ~ |
| 65 | pk_from_sk | 94.8 | 101.3 | +6.9% / +7.6% / +7.7% | 1.8% | **slower** |
| 65 | sign (deterministic) | 358.1 | 395.6 | +10.5% / +9.6% / +11.5% | 46.3% | ~ |
| 65 | sign (hedged) | 348.4 | 384.4 | +10.3% / +9.4% / +11.3% | 46.8% | ~ |
| 65 | verify | 38.2 | 38.3 | +0.3% / -0.1% / +0.2% | 39.1% | ~ |
| 65 | verifying_key | 27.9 | 27.9 | -0.1% / -0.4% / +0.2% | 1.6% | ~ |
| 65 | prepared verify | 11.1 | 11.1 | +0.0% / +0.2% / +0.3% | 46.9% | ~ |
| 65 | keygen (aws-lc-rs) | 41.8 | 41.3 | -1.3% / -0.7% / -0.9% | 56.4% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.1 | 36.3 | -2.0% / -0.9% / -0.6% | 40.5% | (control) |
| 87 | keygen | 180.9 | 192.2 | +6.3% / +6.5% / +7.0% | 58.5% | ~ |
| 87 | pk_from_sk | 160.8 | 174.4 | +8.5% / +7.9% / +8.0% | 0.7% | **slower** |
| 87 | sign (deterministic) | 446.8 | 504.2 | +12.8% / +12.7% / +12.0% | 48.9% | ~ |
| 87 | sign (hedged) | 404.7 | 454.7 | +12.4% / +11.6% / +12.3% | 49.1% | ~ |
| 87 | verify | 60.4 | 60.4 | +0.0% / +0.0% / -0.0% | 0.4% | ~ |
| 87 | verifying_key | 46.3 | 46.4 | +0.3% / +0.2% / +0.3% | 24.3% | ~ |
| 87 | prepared verify | 14.9 | 14.8 | -0.3% / -0.2% / -0.4% | 0.9% | ~ |
| 87 | keygen (aws-lc-rs) | 64.0 | 63.2 | -1.4% / -1.2% / -1.2% | 0.7% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.2 | 56.4 | -1.3% / -1.1% / -1.4% | 0.5% | (control) |
