
#### mac1: old-mac (A) vs new-mac (B), microseconds; control 0.4%; clean cells old-mac 59/210, new-mac 46/210

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | keygen | ours | 36.05 | 36.29 | +0.6% | +0.6% .. +0.6% (1) | 0.1% | ~ |
| 44 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 44 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 44 | sign (hedged) | ours | 136.68 | 135.81 | -0.6% | -1.2% .. -0.2% (2) | 1.0% | ~ |
| 44 | verify | ours | | | | | | n/a (too few clean passes) |
| 44 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 44 | prepared verify | ours | 6.57 | 6.58 | +0.1% | -0.5% .. -0.5% (1) | 0.8% | ~ |
| 44 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | verify | aws-lc-rs | 11.35 | 11.40 | +0.4% | +0.1% .. +0.1% (1) | 1.0% | ~ |
| 65 | keygen | ours | 74.91 | 74.82 | -0.1% | +0.4% .. +0.5% (2) | 1.4% | ~ |
| 65 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 65 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 65 | sign (hedged) | ours | 232.43 | 226.37 | -2.6% | -5.3% .. -5.3% (1) | 6.1% | ~ |
| 65 | verify | ours | | | | | | n/a (too few clean passes) |
| 65 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 65 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 65 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | keygen | ours | | | | | | n/a (too few clean passes) |
| 87 | pk_from_sk | ours | 97.75 | 98.24 | +0.5% | +1.2% .. +1.2% (1) | 2.6% | ~ |
| 87 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | ours | | | | | | n/a (too few clean passes) |
| 87 | verify | ours | 39.45 | 41.96 | +6.4% | +8.8% .. +8.8% (1) | 5.5% | ~ |
| 87 | verifying_key | ours | 28.77 | 29.97 | +4.2% | +8.8% .. +8.8% (1) | 8.9% | ~ |
| 87 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 87 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |

#### mac1: old-mac-z (A) vs new-mac-z (B), microseconds; control 0.6%; clean cells old-mac-z 44/210, new-mac-z 50/210

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | keygen | ours | 39.79 | 40.83 | +2.6% | +2.4% .. +2.4% (1) | 0.7% | ~ |
| 44 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 44 | sign (deterministic) | ours | 183.34 | 184.25 | +0.5% | +0.1% .. +0.1% (1) | 2.8% | ~ |
| 44 | sign (hedged) | ours | | | | | | n/a (too few clean passes) |
| 44 | verify | ours | | | | | | n/a (too few clean passes) |
| 44 | verifying_key | ours | 9.90 | 9.96 | +0.6% | -0.1% .. -0.1% (1) | 3.1% | ~ |
| 44 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 44 | keygen | aws-lc-rs | 11.90 | 11.98 | +0.6% | -0.2% .. -0.2% (1) | 6.2% | ~ |
| 44 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | keygen | ours | 81.29 | 82.79 | +1.8% | +1.3% .. +3.0% (2) | 2.3% | ~ |
| 65 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 65 | sign (deterministic) | ours | 300.74 | 303.13 | +0.8% | -0.1% .. -0.1% (1) | 1.8% | ~ |
| 65 | sign (hedged) | ours | 293.67 | 290.60 | -1.0% | -0.3% .. +0.3% (2) | 2.2% | ~ |
| 65 | verify | ours | 24.64 | 24.44 | -0.8% | -0.4% .. -0.4% (1) | 1.4% | ~ |
| 65 | verifying_key | ours | 16.84 | 16.81 | -0.2% | -0.2% .. -0.2% (1) | 1.5% | ~ |
| 65 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 65 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | keygen | ours | | | | | | n/a (too few clean passes) |
| 87 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 87 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | ours | | | | | | n/a (too few clean passes) |
| 87 | verify | ours | | | | | | n/a (too few clean passes) |
| 87 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 87 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 87 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |

#### mac1: new-mac (A) vs new-mac-z (B), microseconds; control 2.2%; clean cells new-mac 46/210, new-mac-z 50/210

| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |
|---|---|---|---|---|---|---|---|---|
| 44 | keygen | ours | | | | | | n/a (too few clean passes) |
| 44 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 44 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 44 | sign (hedged) | ours | | | | | | n/a (too few clean passes) |
| 44 | verify | ours | | | | | | n/a (too few clean passes) |
| 44 | verifying_key | ours | 9.93 | 9.96 | +0.3% | +1.0% .. +1.0% (1) | 3.1% | ~ |
| 44 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 44 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 44 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | keygen | ours | 74.82 | 82.79 | +10.7% | +12.5% .. +12.5% (1) | 2.3% | ~ |
| 65 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 65 | sign (deterministic) | ours | 231.42 | 303.13 | +31.0% | +30.6% .. +30.6% (1) | 1.8% | ~ |
| 65 | sign (hedged) | ours | 226.37 | 290.60 | +28.4% | +27.9% .. +27.9% (1) | 2.2% | ~ |
| 65 | verify | ours | | | | | | n/a (too few clean passes) |
| 65 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 65 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 65 | keygen | aws-lc-rs | 20.89 | 21.36 | +2.2% | +3.4% .. +3.4% (1) | 0.9% | ~ |
| 65 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 65 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | keygen | ours | | | | | | n/a (too few clean passes) |
| 87 | pk_from_sk | ours | | | | | | n/a (too few clean passes) |
| 87 | sign (deterministic) | ours | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | ours | | | | | | n/a (too few clean passes) |
| 87 | verify | ours | | | | | | n/a (too few clean passes) |
| 87 | verifying_key | ours | | | | | | n/a (too few clean passes) |
| 87 | prepared verify | ours | | | | | | n/a (too few clean passes) |
| 87 | keygen | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | sign (hedged) | aws-lc-rs | | | | | | n/a (too few clean passes) |
| 87 | verify | aws-lc-rs | | | | | | n/a (too few clean passes) |
