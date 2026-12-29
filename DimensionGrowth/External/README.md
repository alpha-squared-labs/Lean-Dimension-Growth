# External Lean Sources

This directory contains the upstream modules required by the manuscript's Lean proofs, together with their transitive imports. The modules retain their upstream import names. Files marked `Modified by DimensionGrowth` contain local changes, including API updates for Lean 4.37 and the pinned Mathlib revision, fixes for declaration name collisions between libraries, import refactoring, proof elaboration fixes, and documentation edits.

| Upstream project | Pinned commit | Included modules | Modified or added modules | Local sources and license | Upstream |
| --- | --- | ---: | ---: | --- | --- |
| Stacks | `ea58435651f8d008abd1b5ec5e534e75a56957bb` | 21,995 | 949 | [StacksCore](Stacks/StacksCore/), [StacksFrontier](Stacks/StacksFrontier/), [Apache 2.0](Stacks/LICENSE) | [Pinned revision](https://github.com/AxiomMath/Stacks/tree/ea58435651f8d008abd1b5ec5e534e75a56957bb) |
| TauCeti | `76161b5bdcd3de41c082299e49a89d93c588fb3f` | 921 | 81 | [TauCeti](TauCeti/TauCeti/), [Apache 2.0](TauCeti/LICENSE) | [Pinned revision](https://github.com/TauCetiProject/TauCeti/tree/76161b5bdcd3de41c082299e49a89d93c588fb3f) |

Some TauCeti declarations use the `tauCeti_` prefix within their original namespace to avoid name collisions with Stacks. For example, `leanexport` can load both `Polynomial.tauCeti_derivative_surjective` from TauCeti and `Polynomial.derivative_surjective` from Stacks.

Lake loads Stacks from this directory. TauCeti is a Lean library within the DimensionGrowth package. [Main package configuration](../../lakefile.toml) · [Stacks configuration](Stacks/lakefile.toml)
