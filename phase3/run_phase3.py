"""Master runner for Phase 3 Computational Quantum Mechanics Research."""

import time
from phase3.pillar1_localization import run_pillar1
from phase3.pillar2_broadband import run_pillar2
from phase3.pillar3_floquet_tdse import run_pillar3
from phase3.pillar4_2d_peierls import run_pillar4
from phase3.pillar5_field_emission import run_pillar5


def main():
    t0 = time.time()
    print("=== PHASE 3 QUANTUM MECHANICS RESEARCH PIPELINE ===")
    run_pillar1()
    run_pillar2()
    run_pillar3()
    run_pillar4()
    run_pillar5()
    print(f"=== ALL 5 PHASE 3 PILLARS COMPLETED IN {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
