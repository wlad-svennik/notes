# Sources and credits

The NF + AxCount construction and reductions are by R. Gutin. The register architecture is due to Andrew J. Wade. The companion NF paper is by R. Gutin and E. Glazer. The search, implementation and verification used AI assistance.

- The reference word and machine in `BBOptimiser/data` come from [NF + AxCount in 136 states](https://github.com/wlad-svennik/notes/tree/6a62fe28c78bd6be2d929f842409b42dccfc2e1a/nf-axcount-bb136). The initial layout was recovered from the decoder by BBOptimiser.
- The controller edits come from `NFTransfer/Base/check.py`, the shared NF + CS 142 and OpenTuring work, and the [135-state predecessor](https://github.com/wlad-svennik/notes/tree/f9ffdbbe8c60a01fc62a23a5e09e2f76bc82cd4b/nf-axcount-bb135).
- The eight header files in `BBOptimiser/decoder` come from `BBOptimiser.zip`. These adapt R. Gutin’s `NF130_Axiom_Search.zip` and `NF_AxCount_136.zip`, including the tree mutation, scanning, matching and relay code. The search driver `axs.cpp` uses these routines with a variable proof word and a pool of candidates.
- The assembly and finite verification code adapts BBOptimiser’s `layouts.py` and `verify.py` and NFTransfer’s `check.py`. Their sources include [inspect_layout.py](https://github.com/wlad-svennik/notes/blob/main/nf-fiber-bb143/inspect_layout.py), [walk.py](https://github.com/wlad-svennik/notes/blob/main/nf-fiber-bb143/walk.py) and the pure NF 130 verification archive.
- The six-rule architecture and earlier test vectors trace back to the [NF132 release](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210) by E. Glazer, R. Gutin and contributors.
