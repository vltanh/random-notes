# Verification

Run these commands at the package root.

```bash
python checks/verify.py
python code/project.py examples/two-galls.json examples/four-taxon-gene.json
sha256sum -c palomar-source.sha256
```

The exact verifier compares blob decomposition against a separate exhaustive algorithm that enumerates full switchings and obtains cut sides by traversing the switched network. It independently finds bridges by removing each arc. The suite covers 108 rooted binary networks, 1,944 coverage masks, 20,412 assignments, 35,964 coordinate state profiles and 5,581 split marginals. In the explicit two-gall example the bridge split has two, three or four coordinate witnesses with probabilities 1/4, 1/2 and 1/4, respectively. Its display probability is one and its RF distribution is concentrated at zero. [Recorded counts](checks/results.json)

For the optional native replay, build SplitAligner Fast at `8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d` following its own build instructions. Pass its executable and an existing scratch directory. The two fixtures check recovered and unrecovered fused groups from the native `composites.jsonl`. [Pinned native source](https://github.com/wujiaqi06/SplitAligner/tree/8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d/fast)

```bash
python checks/verify.py --native-splitaligner /path/to/splitalignerfast --scratch /path/to/scratch
```

The paper was rendered from its checked-in TeX source. The archive includes its source, reference implementation, tests, fixtures, formal statements and exact Lean dependencies. Challenge and Solution state the same nine theorems. Their proof bodies remain `sorry`. Lean and Comparator were deferred as requested.
