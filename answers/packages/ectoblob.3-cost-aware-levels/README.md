# Cost-optimal ECToBlob levels

Draft partial answer to [ectoblob.3](../../../questions/ectoblob.3.json). Given finite calibration scenarios with true and false edge losses, choose optimal nonincreasing T1 and star levels under either early or late paper selection. The package also records a one-quartet obstruction without separation and the difference between the paper's post-star selector and the released MSCquartets 3.3 selector.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research and verification record](docs/RESEARCH.md)
- [Threshold optimizer](src/levels.py) and [exact checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar source](SUBMISSION.md)

Run `python -B checks/verify.py`. Each `Scenario` accepts exact combined star scores, the true subset of candidate splits, and a callback returning the post-star sequence of retained split sets and tree T1 scores. A `Batch` specifies a finite scenario law and optional level bands for one sample size. Run `optimal_schedule(batches, rule="early")` to return the two levels at each size and their exact weighted edge loss. The callback can use the source's bi, quad or dynamic mul behavior.

Use the actual source p-values for exact comparisons at boundaries. When starting from the release's `treeList`, `source_trace_from_release` drops its pre-star diagnostic row after the rows have been converted to `Step` values. The helper follows the paper's post-star rule. R, Lean and Comparator execution are deferred.
