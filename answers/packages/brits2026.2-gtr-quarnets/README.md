# Exact trinet tests and generic level-one identifiability under GTR

A partial answer to `brits2026.2`. It separates every strict level-one network with a cycle from every tree in the displayed-tree model with one unknown, common GTR generator per network. A local decoder proves generic topology identifiability for every binary level-one network. It gives full topology identifiability up to triangle directions for single-cycle networks, networks with only pendant hybrid attachments, and F81.

The exceptional double-triangle test and the scope of the common-generator assumption are described in the [paper](docs/paper.pdf), its [TeX source](docs/paper.tex) and the [research record](docs/RESEARCH.md).

Run `python checks/verify.py` from this directory for the exact arithmetic checker. It uses a supplied rational orthogonal stationary basis. The manuscript explains how an observed pair operator supplies a basis, including repeated eigenvalues. The package includes a [standalone source archive](GTRQuarnets-source.tar.gz), a [complete bundle](submission.zip) and [four draft Lean statements](lean/README.md). Lean and Comparator compilation were deferred.
