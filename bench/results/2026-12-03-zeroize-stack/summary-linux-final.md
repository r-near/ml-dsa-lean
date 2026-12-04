
#### old-nc-z (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 1.7% / 1.9% / 3.5%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 71.4 | 73.6 | +3.2% / +2.7% / +3.0% | 0.8% | ~ |
| 44 | pk_from_sk | 63.5 | 64.3 | +1.2% / +0.3% / +3.0% | 0.3% | ~ |
| 44 | signing_key (boxed) | 53.2 | 55.3 | +4.0% / +4.0% / +4.0% | 0.6% | **slower** |
| 44 | sign (deterministic) | 288.3 | 294.0 | +2.0% / +2.9% / +2.2% | 1.2% | ~ |
| 44 | sign (hedged) | 274.4 | 279.9 | +2.0% / +2.9% / +2.1% | 1.1% | ~ |
| 44 | verify | 38.9 | 38.7 | -0.5% / -0.6% / -0.2% | 0.6% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.6 | +1.7% / +1.0% / +0.5% | 0.5% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.9 | 22.7 | -0.7% / +0.1% / +1.2% | 2.5% | (control) |
| 65 | keygen | 152.2 | 152.1 | -0.0% / +0.1% / -0.2% | 0.2% | ~ |
| 65 | pk_from_sk | 111.0 | 110.7 | -0.3% / +1.6% / +0.5% | 0.3% | ~ |
| 65 | signing_key (boxed) | 93.5 | 97.2 | +4.0% / +4.4% / +4.4% | 1.1% | **slower** |
| 65 | sign (deterministic) | 456.0 | 463.9 | +1.7% / +2.8% / +2.6% | 0.7% | ~ |
| 65 | sign (hedged) | 442.6 | 450.4 | +1.8% / +2.8% / +2.5% | 0.7% | ~ |
| 65 | verify | 58.2 | 58.3 | +0.1% / +0.2% / -0.3% | 0.5% | ~ |
| 65 | keygen (aws-lc-rs) | 41.3 | 41.7 | +0.9% / -0.3% / +1.4% | 1.0% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.8 | 36.9 | +0.4% / +1.9% / +1.5% | 0.5% | (control) |
| 87 | keygen | 199.6 | 203.2 | +1.8% / +2.6% / +2.5% | 0.4% | ~ |
| 87 | pk_from_sk | 183.5 | 186.9 | +1.8% / +2.0% / +2.2% | 0.3% | ~ |
| 87 | signing_key (boxed) | 157.1 | 167.0 | +6.3% / +6.4% / +6.5% | 1.5% | **slower** |
| 87 | sign (deterministic) | 571.9 | 594.3 | +3.9% / +3.3% / +2.3% | 0.7% | ~ |
| 87 | sign (hedged) | 513.6 | 535.1 | +4.2% / +3.4% / +2.7% | 0.6% | ~ |
| 87 | verify | 95.5 | 95.4 | -0.1% / -0.3% / -0.2% | 0.5% | ~ |
| 87 | keygen (aws-lc-rs) | 64.6 | 64.8 | +0.2% / +1.8% / +1.9% | 0.5% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 56.7 | 57.6 | +1.7% / +1.8% / +3.5% | 0.5% | (control) |

#### old-nc (A) vs new-nc (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 2.0% / 1.9% / 1.9%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 68.0 | 67.7 | -0.4% / -0.3% / -0.4% | 0.4% | ~ |
| 44 | pk_from_sk | 58.2 | 58.3 | +0.2% / +0.2% / +0.1% | 0.7% | ~ |
| 44 | signing_key (boxed) | 48.5 | 48.1 | -0.9% / -0.9% / -0.8% | 2.3% | ~ |
| 44 | sign (deterministic) | 259.7 | 260.5 | +0.3% / +0.3% / +0.3% | 0.9% | ~ |
| 44 | sign (hedged) | 247.7 | 248.0 | +0.1% / +0.1% / +0.2% | 0.9% | ~ |
| 44 | verify | 38.8 | 38.8 | -0.0% / -0.3% / -0.1% | 0.5% | ~ |
| 44 | keygen (aws-lc-rs) | 24.2 | 24.4 | +1.0% / +1.0% / +0.8% | 0.3% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 22.9 | 23.1 | +1.2% / +1.0% / +1.3% | 1.6% | (control) |
| 65 | keygen | 147.1 | 145.5 | -1.1% / -1.1% / -1.1% | 0.3% | ~ |
| 65 | pk_from_sk | 102.1 | 102.1 | +0.0% / -0.3% / -0.1% | 0.6% | ~ |
| 65 | signing_key (boxed) | 85.0 | 85.6 | +0.6% / +0.6% / +0.5% | 0.5% | ~ |
| 65 | sign (deterministic) | 413.2 | 412.5 | -0.2% / -0.2% / -0.3% | 0.7% | ~ |
| 65 | sign (hedged) | 401.5 | 400.7 | -0.2% / -0.1% / -0.3% | 0.7% | ~ |
| 65 | verify | 58.2 | 58.1 | -0.1% / -0.0% / -0.0% | 0.5% | ~ |
| 65 | keygen (aws-lc-rs) | 41.2 | 41.7 | +1.3% / +0.8% / +1.2% | 0.7% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 36.9 | 37.3 | +0.9% / +1.2% / +1.1% | 1.2% | (control) |
| 87 | keygen | 190.3 | 191.3 | +0.5% / +0.5% / +0.5% | 0.5% | ~ |
| 87 | pk_from_sk | 174.0 | 173.4 | -0.3% / -0.3% / -0.3% | 0.5% | ~ |
| 87 | signing_key (boxed) | 149.3 | 149.2 | -0.1% / +0.3% / +0.1% | 0.7% | ~ |
| 87 | sign (deterministic) | 521.6 | 522.6 | +0.2% / +0.2% / +0.2% | 0.4% | ~ |
| 87 | sign (hedged) | 471.8 | 473.0 | +0.3% / +0.3% / +0.2% | 0.4% | ~ |
| 87 | verify | 95.6 | 95.6 | -0.0% / -0.0% / +0.1% | 0.4% | ~ |
| 87 | keygen (aws-lc-rs) | 64.7 | 65.5 | +1.3% / +1.5% / +1.4% | 0.5% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 56.6 | 57.7 | +2.0% / +1.9% / +1.9% | 0.3% | (control) |

#### new-nc (A) vs new-nc-z (B), at pad0, pad672, pad2752; control (aws-lc-rs |change|, max) 1.8% / 0.9% / 1.5%

| set | operation | A µs | B µs | change at pad0 / pad672 / pad2752 | max spread | verdict |
|---|---|---|---|---|---|---|
| 44 | keygen | 67.7 | 73.6 | +8.7% / +7.6% / +8.7% | 0.4% | **slower** |
| 44 | pk_from_sk | 58.3 | 64.3 | +10.2% / +9.6% / +10.4% | 0.7% | **slower** |
| 44 | signing_key (boxed) | 48.1 | 55.3 | +14.9% / +14.5% / +15.0% | 2.2% | **slower** |
| 44 | sign (deterministic) | 260.5 | 294.0 | +12.9% / +14.3% / +12.1% | 0.4% | **slower** |
| 44 | sign (hedged) | 248.0 | 279.9 | +12.8% / +14.3% / +11.6% | 0.4% | **slower** |
| 44 | verify | 38.8 | 38.7 | -0.3% / -0.1% / +0.2% | 0.6% | ~ |
| 44 | keygen (aws-lc-rs) | 24.4 | 24.6 | +0.6% / -0.1% / -0.9% | 0.4% | (control) |
| 44 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 44 | verify (aws-lc-rs) | 23.1 | 22.7 | -1.8% / -0.8% / +0.0% | 2.3% | (control) |
| 65 | keygen | 145.5 | 152.1 | +4.6% / +4.8% / +4.6% | 0.3% | **slower** |
| 65 | pk_from_sk | 102.1 | 110.7 | +8.5% / +9.7% / +7.7% | 0.3% | **slower** |
| 65 | signing_key (boxed) | 85.6 | 97.2 | +13.6% / +13.1% / +14.0% | 1.1% | **slower** |
| 65 | sign (deterministic) | 412.5 | 463.9 | +12.5% / +12.5% / +13.3% | 0.7% | **slower** |
| 65 | sign (hedged) | 400.7 | 450.4 | +12.4% / +12.3% / +13.3% | 0.7% | **slower** |
| 65 | verify | 58.1 | 58.3 | +0.3% / +0.4% / -0.2% | 0.5% | ~ |
| 65 | keygen (aws-lc-rs) | 41.7 | 41.7 | -0.2% / -0.9% / +0.3% | 1.0% | (control) |
| 65 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 65 | verify (aws-lc-rs) | 37.3 | 36.9 | -0.9% / +0.2% / -0.0% | 1.2% | (control) |
| 87 | keygen | 191.3 | 203.2 | +6.2% / +6.3% / +6.1% | 0.5% | **slower** |
| 87 | pk_from_sk | 173.4 | 186.9 | +7.7% / +7.7% / +7.7% | 0.5% | **slower** |
| 87 | signing_key (boxed) | 149.2 | 167.0 | +11.9% / +11.8% / +11.6% | 1.5% | **slower** |
| 87 | sign (deterministic) | 522.6 | 594.3 | +13.7% / +12.8% / +11.9% | 0.4% | **slower** |
| 87 | sign (hedged) | 473.0 | 535.1 | +13.1% / +12.1% / +11.4% | 0.5% | **slower** |
| 87 | verify | 95.6 | 95.4 | -0.2% / -0.1% / -0.3% | 0.4% | ~ |
| 87 | keygen (aws-lc-rs) | 65.5 | 64.8 | -1.1% / +0.2% / +0.2% | 0.4% | (control) |
| 87 | sign (hedged) (aws-lc-rs) | | | | | n/a (too few clean passes) |
| 87 | verify (aws-lc-rs) | 57.7 | 57.6 | -0.1% / +0.0% / +1.5% | 0.3% | (control) |
