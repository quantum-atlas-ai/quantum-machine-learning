# QuantumMachineLearning

[![CI](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Qatlib](https://img.shields.io/badge/qatlib-70cd56c9-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/70cd56c9acc34b252bae8bc44fa8ed7329d655c2)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[English](README.en.md)

量子机器学习研究线的 Lean 4 形式化：混合量子–经典编码器与非对易数据重上传编码器的泛化界和下界、有限测量下的专家路由与风险校准、专家融合的样本复杂度与共享容量、量子玻尔兹曼机训练保证的各个核心，以及可训练性、储层计算和量子核的单独证书。本仓放 Lean 代码和一份简要的[形式化笔记](docs/formalization.md)；研究记录、证明草稿与论文另行维护。

## 内容

| 主题 | 模块前缀 | 已形式化的结果 |
| --- | --- | --- |
| 二元测量路由器的有限测量停止规则 | `QuantumMachineLearning.FiniteShotQuantumExpertRouting` | dyadic 停止规则与停止转录、有限总体上的风险与预算幂次、双预算校准、稀有输入路由世界的指数下界 |
| 有限校准资源下的风险校准 | `QuantumMachineLearning.FiniteShotRoutingRiskCalibration` | 同一记录上的序贯审查、校准块的置信放大、整数参考日程的计费、一般可测输入律上的菜单选择与固定尾类下的临界下界 |
| 共享专家与配对路由融合的样本复杂度 | `QuantumMachineLearning.HybridExpertFusionSampleComplexity` | 符号计数矩与饱和下界、重叠分配的对偶证书、固定路由与同样本选路由的泛化界、单量子比特实现的风险差下界 |
| 混合量子–经典编码器的泛化 | `QuantumMachineLearning.HybridNeuralEncoderGeneralization` | 联合乘积覆盖定理、训练风险为零而总体风险有下界的反例、预声明证书族的同时选择、得分类复杂度的上下界 |
| 非对易数据重上传编码器的泛化 | `QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization` | 有限总体上的样本符号收缩与置信上尾、相干 ZZ 两种门序的容量与梯度、复位线路类的两侧容量、一般局部 CPTP 线路的总体风险定理 |
| 软专家融合的共享容量 | `QuantumMachineLearning.SoftExpertFusionSharedCapacity` | Walsh 矩恒等式、经验 Rademacher 复杂度与融合列范数的双向比较、一般可测输入上的泛化上下尾、软门交换的分离与样本节省 |
| 量子玻尔兹曼机训练保证 | `QuantumMachineLearning.QuantumBoltzmannTraining` | 指数族校准与坐标下降、带偏 SGD 的迭代、核验证书、势能 Lyapunov 论证、Pauli–Gibbs 模型的算子事实、Hessian 界与反例 |
| 两点正则化后验收敛 | `QuantumMachineLearning.AdaptiveQuantumGpCertification` | `A = K + s I` 下一个保真度对的精确有理恒等式 |
| 稠密 SQ 回归的整数参数 | `QuantumMachineLearning.DenseSqRegression` | Hadamard 族上两个引用多项式相差一个 `κ_F²` 因子 |
| 超图随机块模型的标签恢复 | `QuantumMachineLearning.HypergraphSbmLabelRecovery` | `n = 4`、`q = 3` 实例的精确单边似然证书 |
| 量子储层计算的记忆容量 | `QuantumMachineLearning.QuantumReservoirMemoryLearning` | 固定输入词上记忆任务与乘积任务损失的精确有理分离 |
| 损失集中 | `QuantumMachineLearning.TrainabilityConcentration` | 有限原子空间上的中心化常数 8 尾界 |
| 路径 IQP 的可训练性 | `QuantumMachineLearning.PathIQPTraining` | 局部矩恒等式与边余弦坐标的精确恢复 |

各模块核验的内容与未形式化的边界见[形式化笔记](docs/formalization.md)。

## 构建

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录执行：

```sh
lake exe get_cache
lake build
```

`lake exe get_cache` 是 [Qatlib](https://github.com/quantum-atlas-ai/qatlib) 提供的脚本，按 `lake-manifest.json` 锁定的提交取回 Mathlib、Physlib 与 Qatlib 的预编译产物。

`lake build` 编译库 `QuantumMachineLearning` 和 `verification/` 下的严格消费者。两个目标都以 `warningAsError = true` 编译。`AxiomAudit` 在编译期检查库内每条定理的公理依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

## 依赖

依赖公开库 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)，提交由 `lake-manifest.json` 锁定；Qatlib 带来 Mathlib 与 Physlib `v4.35.0`，另有两个模块直接 import Physlib 的 `QuantumInfo`。Lean 为 `v4.35.0`。

## 许可与来源

[Apache-2.0](./LICENSE)。代码来源见 [NOTICE](./NOTICE)。
