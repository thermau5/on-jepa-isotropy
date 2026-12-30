# On JEPA Isotropy

Code for the NeurIPS 2026 paper [*On JEPA Isotropy*](https://arxiv.org/abs/2612.47036).

## Abstract

We study the empirical risk minimization (ERM) of linear Joint-Embedding Predictive Architecture (JEPA) and identify its key conditions for optimality. By casting the embedding bottleneck as a rank constraint, we formulate JEPA as a reduced-rank regression problem and study ERM via standard oracle inequality. We show that JEPA's oracle risk decreases as its encoder retains more features until it saturates at the bottleneck. Complementarily, JEPA's excess risk is governed by the spectrum of its predictions. JEPA thus reaches optimality at a flat prediction spectrum without requiring an isotropic embedding. We term these conditions *predictive isotropy* and *encoder isotropy*, respectively. We establish that the former, enforced by a regularizer, subsumes canonical JEPA designs based on the latter. Experiments corroborate our theory, and our regularizer lowers the test risk and generalization gap of the existing paradigm.

## This repository

The synthetic experiments use linear-Gaussian data with known population operators. The real-image experiments train a JEPA on 8×8 digits, MNIST, CIFAR-10 and CIFAR-100.

| Path | Contents |
|------|----------|
| `data/` | Linear-Gaussian synthetic generators |
| `models/` | OLS and reduced-rank regression solvers |
| `metrics/` | Rank, spectrum, and subspace-recovery metrics |
| `experiments/` | Experiment scripts, plus `run_all.py` |
| `configs/` | Per-experiment YAML configs |
| `plots/` | Figure generation |
| `tests/` | pytest suite |
| `lean/` | Lean 4 proofs of the numbered results, listed in `lean/README.md` |
| `simulation/` | Monte Carlo check of the expansions in Appendices C.10 and C.11 |

## Requirements

Python 3.10 or later.

```bash
pip install numpy scipy pandas matplotlib scikit-learn pyyaml torch torchvision pytest
```

## Reproducing the paper

To reproduce every figure and Table 1, run these commands in order from the repository root. Later steps read the CSVs that earlier steps write to `results/`, and the figures end up in `figures/`. We average most sweeps over ten seeds and Figure 8 over 128. The completion figures show seed 0.

```bash
# 1. Synthetic experiments (Figures 1 and 3 to 10)
python -m experiments.run_all
python -m plots.plot_main

# 2. Real-image sweeps behind Table 1
python -m experiments.exp_jepa_digits --config configs/jepa_digits_cca.yaml --output results/exp_jepa_digits_cca.csv
for task in mnist cifar10 cifar100; do
    python -m experiments.exp_jepa_images --config configs/jepa_${task}_cca.yaml --output results/exp_jepa_${task}_cca.csv
done

# 3. Whitened encoder-embedding Gaussianity of the Table 1 runs
python -m experiments.exp_jepa_shape

# 4. Real-image figures
python -m plots.plot_jepa_diagnostics  # Figures 14 to 17
python -m plots.plot_jepa_samples      # Figures 2 and 11 to 13
```

A CPU is enough for the synthetic experiments and the 8×8 digits. MNIST and CIFAR need a GPU and download their data into `data/` on first use. Each of these sweeps takes under an hour on one RTX 4090. We used Python 3.13 and PyTorch 2.11.

| Paper item | Data | Script |
|------------|------|--------|
| Figure 1, post-saturation conditioning | `results/exp_post_saturation.csv` | `plots.plot_main` |
| Table 1, regularizer comparison on real images | `results/exp_jepa_{task}_cca.csv` | see below |
| Figure 2, MNIST completions | retrains each objective at seed 0 | `plots.plot_jepa_samples` |
| Figure 3, reduction to RRR | `results/exp_reduction_diagnostics.csv` | `plots.plot_main` |
| Figure 4, rank saturation | `results/exp_k_saturation.csv` | `plots.plot_main` |
| Figure 5, target heterogeneity | `results/exp_heterogeneity.csv` | `plots.plot_main` |
| Figure 6, embedding bottleneck | `results/exp_bottleneck.csv` | `plots.plot_main` |
| Figure 7, oracle inequality | `results/exp_unified_risk.csv` | `plots.plot_main` |
| Figure 8, predictive isotropy | `results/exp_predictive_isotropy.csv` | `plots.plot_main` |
| Figure 9, concentration bounds | `results/exp_heterogeneity.csv`, `results/exp_post_saturation.csv`, 8×8 digits | `plots.plot_main` |
| Figure 10, gauge factorization | `results/exp_gauge_factorization.csv` | `plots.plot_main` |
| Figures 11 to 13, 8×8 digits, CIFAR-10 and CIFAR-100 completions | retrains each objective at seed 0 | `plots.plot_jepa_samples` |
| Figures 14 to 17, regularizer diagnostics | `results/exp_jepa_{task}_cca.csv`, `results/exp_jepa_shape.csv` | `plots.plot_jepa_diagnostics` |

For Table 1, we pick the weight of each regularizer by its mean validation latent risk (`table1_runs` in `plots/plot_jepa_diagnostics.py`) and report the mean and standard error over seeds. The columns come from `latent_test_mse`, `latent_gap`, `pixel_test_mse`, `fg_mse` and `train_seconds`, with both pixel errors in units of 10⁻². Tables 2 and 3 list the settings and the models.

## Lean proofs

Every numbered result also has a Lean 4 proof. To find the theorem for a given result, see `lean/README.md`. You need [elan](https://github.com/leanprover/elan) and about 10 GB of free memory to build it.

```bash
cd lean
lake exe cache get
lake build
```

## Other scripts

These scripts run the pixel-target regularizer experiments and the tests.

```bash
python -m experiments.exp_regularizer_mnist      # MNIST MLP regularizer diagnostic
python -m experiments.exp_regularizer_mnist_gpu  # MNIST CNN regularizer diagnostic
python -m experiments.exp_regularizer_cifar_gpu  # CIFAR-10 regularizer diagnostic
python -m experiments.exp_regularizer_cifar_gpu --config configs/regularizer_cifar100.yaml --output results/exp_regularizer_cifar100.csv  # CIFAR-100 variant
python -m plots.plot_regularizer_mnist_gpu          # MNIST regularizer figure
python -m plots.plot_regularizer_cifar_gpu          # CIFAR-10/100 regularizer figures
python -m plots.plot_regularizer_digits_samples     # 8x8-digit completions
python -m plots.plot_regularizer_mnist_samples      # MNIST MLP completions
python -m plots.plot_regularizer_mnist_gpu_samples  # MNIST CNN completions
python -m plots.plot_regularizer_cifar_gpu_samples  # CIFAR-10/100 completions
python simulation/check_c10_c11.py                  # Monte Carlo check of Appendices C.10 and C.11, saved output in simulation/result.txt
pytest                                              # run tests
```

## Citation

```bibtex
@inproceedings{lin2026on,
  title={On {JEPA} Isotropy},
  author={Thomas Y.L. Lin and Han Liu and Jerry Yao-Chieh Hu},
  booktitle={The Fortieth Annual Conference on Neural Information Processing Systems},
  year={2026},
  url={https://arxiv.org/abs/2612.47036}
}
```
