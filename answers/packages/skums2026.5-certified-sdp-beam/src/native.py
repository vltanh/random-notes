"""Optional process adapter for Skums's MATLAB/YALMIP/MOSEK relaxation."""

import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def matlab_ranker(sdptree_code, scratch_dir, *, mode="profile", max_depth=None):
    """Return a beam ranker using sdp_rank.m and an existing native installation.

    Set MATLABPATH or startup.m to make YALMIP and MOSEK available.
    Scratch is an explicit existing disk-backed directory.
    """
    if mode not in ("profile", "separability"):
        raise ValueError("unknown SDP ranking")
    if max_depth is not None and max_depth < 2:
        raise ValueError("max_depth must be at least two")
    code = str(Path(sdptree_code).resolve())
    scratch = Path(scratch_dir).resolve()
    script = Path(__file__).resolve().parent

    def rank(distance):
        m = len(distance)
        depth = min(m - 1, max_depth) if max_depth is not None else m - 1
        with TemporaryDirectory(prefix="bme-priority-", dir=scratch) as work:
            source = Path(work) / "distance.csv"
            target = Path(work) / "ranked.csv"
            with source.open("w", newline="") as handle:
                csv.writer(handle).writerows([float(entry) for entry in row] for row in distance)
            environment = dict(os.environ,
                               BME_BEAM_SDPTREE_CODE=code,
                               BME_BEAM_DISTANCE_CSV=str(source),
                               BME_BEAM_PAIRS_CSV=str(target),
                               BME_BEAM_DEPTH=str(depth),
                               BME_BEAM_HEURISTIC=mode)
            subprocess.run(["matlab", "-batch", "sdp_rank"], cwd=script,
                           env=environment, check=True)
            with target.open(newline="") as handle:
                return [tuple(map(int, row)) for row in csv.reader(handle)]

    return rank
