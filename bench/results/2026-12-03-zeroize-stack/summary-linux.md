
#### old-nc-z (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 1.6% / 1.7% / 2.9%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 71.4 | 73.1 | +2.4% / +2.4% / +2.1% | 0.4% | ~ |
| 44 | pk_from_sk | 63.5 | 65.3 | +2.7% / +1.9% / +3.0% | 0.4% | **slower** |
| 44 | signing_key (boxed) | 53.1 | 55.9 | +5.4% / +5.5% / +6.4% | 0.9% | **slower** |
| 44 | sign (deterministic) | 287.6 | 288.5 | +0.3% / +1.0% / +0.4% | 0.4% | ~ |
| 44 | sign (hedged) | 273.6 | 274.8 | +0.4% / +1.1% / +0.5% | 0.4% | ~ |
| 44 | verify | 38.8 | 38.6 | -0.5% / -0.4% / -0.0% | 0.4% | ~ |
| 44 | keygen (aws-lc-rs) | 24.1 | 24.4 | +1.3% / +0.4% / +0.1% | 0.7% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.9 | 22.5 | -1.6% / -0.5% / +0.7% | 1.5% | (control) |
| 65 | keygen | 151.9 | 150.9 | -0.7% / -0.6% / -0.7% | 0.3% | ~ |
| 65 | pk_from_sk | 110.9 | 109.8 | -1.0% / -0.7% / -0.2% | 0.4% | ~ |
| 65 | signing_key (boxed) | 93.3 | 96.1 | +3.0% / +3.4% / +3.4% | 1.1% | **slower** |
| 65 | sign (deterministic) | 454.9 | 457.5 | +0.6% / +1.1% / +1.1% | 0.8% | ~ |
| 65 | sign (hedged) | 441.7 | 444.6 | +0.7% / +1.0% / +1.0% | 0.8% | ~ |
| 65 | verify | 58.1 | 58.2 | +0.1% / -0.0% / -0.4% | 0.6% | ~ |
| 65 | keygen (aws-lc-rs) | 41.2 | 41.6 | +0.9% / -0.6% / +1.2% | 1.0% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.8 | 36.9 | +0.2% / +1.7% / +1.5% | 1.0% | (control) |
| 87 | keygen | 199.2 | 200.6 | +0.7% / +1.7% / +1.4% | 0.2% | ~ |
| 87 | pk_from_sk | 183.2 | 186.6 | +1.8% / +1.7% / +3.7% | 0.3% | **slower** |
| 87 | signing_key (boxed) | 156.8 | 166.1 | +5.9% / +5.7% / +5.7% | 1.5% | **slower** |
| 87 | sign (deterministic) | 570.7 | 578.1 | +1.3% / +1.5% / +0.8% | 0.9% | ~ |
| 87 | sign (hedged) | 512.7 | 521.2 | +1.7% / +1.7% / +1.2% | 0.9% | ~ |
| 87 | verify | 95.5 | 95.4 | -0.1% / -0.2% / -0.2% | 0.4% | ~ |
| 87 | keygen (aws-lc-rs) | 64.6 | 64.3 | -0.4% / +1.2% / +1.2% | 0.6% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 56.8 | 57.4 | +1.1% / +1.1% / +2.9% | 0.7% | (control) |

#### old-nc (A) vs new-nc (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 1.8% / 1.9% / 1.9%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 68.0 | 67.6 | -0.5% / -0.5% / -0.4% | 0.4% | ~ |
| 44 | pk_from_sk | 58.2 | 58.3 | +0.0% / +0.2% / +0.1% | 1.0% | ~ |
| 44 | signing_key (boxed) | 48.5 | 48.1 | -0.7% / -0.8% / -0.8% | 2.9% | ~ |
| 44 | sign (deterministic) | 259.2 | 260.2 | +0.4% / +0.3% / +0.4% | 0.5% | ~ |
| 44 | sign (hedged) | 247.2 | 248.0 | +0.3% / +0.3% / +0.4% | 0.9% | ~ |
| 44 | verify | 38.8 | 38.8 | -0.0% / -0.1% / -0.1% | 0.8% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.4 | +1.0% / +1.0% / +0.9% | 0.5% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.9 | 23.1 | +1.0% / +1.1% / +1.1% | 1.9% | (control) |
| 65 | keygen | 147.0 | 145.4 | -1.1% / -1.1% / -1.2% | 0.7% | ~ |
| 65 | pk_from_sk | 101.9 | 101.8 | -0.1% / -0.6% / -0.2% | 0.5% | ~ |
| 65 | signing_key (boxed) | 85.0 | 85.5 | +0.7% / +0.6% / +0.5% | 0.6% | ~ |
| 65 | sign (deterministic) | 412.7 | 412.4 | -0.1% / -0.2% / -0.1% | 6.5% | ~ |
| 65 | sign (hedged) | 401.0 | 400.5 | -0.1% / -0.2% / +0.0% | 6.4% | ~ |
| 65 | verify | 58.1 | 58.0 | -0.1% / -0.2% / -0.1% | 4.8% | ~ |
| 65 | keygen (aws-lc-rs) | 41.2 | 41.7 | +1.0% / +0.9% / +1.1% | 0.9% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.9 | 37.3 | +1.0% / +1.2% / +1.2% | 0.7% | (control) |
| 87 | keygen | 190.6 | 191.2 | +0.3% / +0.3% / +0.2% | 0.3% | ~ |
| 87 | pk_from_sk | 173.8 | 173.4 | -0.2% / -0.2% / -0.3% | 0.5% | ~ |
| 87 | signing_key (boxed) | 149.1 | 149.0 | -0.0% / +0.2% / +0.0% | 1.0% | ~ |
| 87 | sign (deterministic) | 520.7 | 521.8 | +0.2% / +0.2% / +0.2% | 0.5% | ~ |
| 87 | sign (hedged) | 471.1 | 472.3 | +0.2% / +0.2% / +0.2% | 24.4% | ~ |
| 87 | verify | 95.5 | 95.6 | +0.1% / -0.0% / +0.1% | 0.4% | ~ |
| 87 | keygen (aws-lc-rs) | 64.7 | 65.4 | +1.2% / +1.5% / +1.5% | 5.9% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 56.8 | 57.9 | +1.8% / +1.9% / +1.9% | 0.8% | (control) |

#### new-nc (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 2.4% / 1.3% / 1.3%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 67.6 | 73.1 | +8.1% / +7.2% / +7.9% | 0.4% | **slower** |
| 44 | pk_from_sk | 58.3 | 65.3 | +12.1% / +11.4% / +10.4% | 0.6% | **slower** |
| 44 | signing_key (boxed) | 48.1 | 55.9 | +16.2% / +16.2% / +17.7% | 1.8% | **slower** |
| 44 | sign (deterministic) | 260.2 | 288.5 | +10.9% / +12.2% / +9.9% | 0.5% | **slower** |
| 44 | sign (hedged) | 248.0 | 274.8 | +10.8% / +12.1% / +9.6% | 0.4% | **slower** |
| 44 | verify | 38.8 | 38.6 | -0.7% / -0.3% / -0.2% | 0.8% | ~ |
| 44 | keygen (aws-lc-rs) | 24.4 | 24.4 | +0.1% / -0.8% / -1.3% | 0.5% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 23.1 | 22.5 | -2.4% / -1.3% / -0.5% | 1.9% | (control) |
| 65 | keygen | 145.4 | 150.9 | +3.8% / +4.0% / +4.0% | 0.7% | **slower** |
| 65 | pk_from_sk | 101.8 | 109.8 | +7.9% / +7.4% / +6.9% | 0.4% | **slower** |
| 65 | signing_key (boxed) | 85.5 | 96.1 | +12.4% / +11.9% / +12.9% | 1.1% | **slower** |
| 65 | sign (deterministic) | 412.4 | 457.5 | +10.9% / +10.4% / +11.2% | 6.5% | **slower** |
| 65 | sign (hedged) | 400.5 | 444.6 | +11.0% / +10.3% / +11.0% | 6.4% | **slower** |
| 65 | verify | 58.0 | 58.2 | +0.2% / +0.3% / -0.3% | 4.8% | ~ |
| 65 | keygen (aws-lc-rs) | 41.7 | 41.6 | -0.2% / -1.2% / +0.1% | 0.9% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.3 | 36.9 | -1.2% / +0.0% / -0.1% | 0.5% | (control) |
| 87 | keygen | 191.2 | 200.6 | +4.9% / +5.4% / +4.9% | 0.3% | **slower** |
| 87 | pk_from_sk | 173.4 | 186.6 | +7.6% / +7.3% / +9.4% | 0.5% | **slower** |
| 87 | signing_key (boxed) | 149.0 | 166.1 | +11.4% / +11.0% / +10.8% | 1.5% | **slower** |
| 87 | sign (deterministic) | 521.8 | 578.1 | +10.8% / +10.9% / +10.1% | 0.9% | **slower** |
| 87 | sign (hedged) | 472.3 | 521.2 | +10.4% / +10.2% / +9.7% | 0.9% | **slower** |
| 87 | verify | 95.6 | 95.4 | -0.2% / -0.0% / -0.4% | 0.4% | ~ |
| 87 | keygen (aws-lc-rs) | 65.4 | 64.3 | -1.6% / -0.4% / -0.5% | 0.3% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.9 | 57.4 | -0.7% / -0.6% / +0.8% | 0.8% | (control) |
