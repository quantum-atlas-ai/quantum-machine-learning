# QuantumMachineLearning

[![CI](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Qatlib](https://img.shields.io/badge/qatlib-70cd56c9-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/70cd56c9acc34b252bae8bc44fa8ed7329d655c2)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[English](README.en.md)

量子机器学习研究线的 Lean 4 形式化：混合量子–经典编码器与非对易数据重上传编码器的泛化界和下界、有限测量下的专家路由与风险校准、专家融合的样本复杂度与共享容量、量子玻尔兹曼机训练保证的各个核心，以及可训练性、储层计算和量子核的单独证书。另含特征披露下的学习分离形式化接口、量子参数生成的压缩与去量子化边界、极端 Forrelation 的经典流式空间复杂度、随机带标签热态采样、短路径优化的稀疏图分离，以及四篇文献的形式化：NOPE 样本空间下界与 Forrelation 查询下界、从实验中学习的量子优势、噪声量子实验的信息界、共享拷贝块上的经验检验。本仓放 Lean 代码和一份简要的[形式化笔记](docs/formalization.md)；研究记录、证明草稿与论文另行维护。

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
| 特征披露下的学习分离 | `QuantumMachineLearning.AlignedDiscreteLogLearning` | 精确有限披露模型、统一随机多项式时间纸带算法、预测博弈与可忽略误差、真实与理想训练转录、总体准确率、独立验证集中、放大循环离散对数恢复 |
| 量子参数生成 | `QuantumMachineLearning.QuantumParameterGeneration` | 由计数层得到的精度障碍、积自旋核与配对记录律、带认证算术与物理可行性的配对采样、稀疏覆盖、去量子化、经典模拟、测量数复杂度、核诊断 |
| 经典数据流上的极端 Forrelation | `QuantumMachineLearning.ExtremalForrelationStream` | 两位精确恢复、一位成功界、带标签校准、二维下五遍一位见证 |
| 随机带标签热态采样 | `QuantumMachineLearning.ThermalSamplingAdvantage` | 端点条件态误差、完整 CQ 矩阵、路径到标签的分组 |
| 截断势与稀疏图分离 | `QuantumMachineLearning.ShortPath` | 离散截断势、固定时钟、平衡切片上的稀疏图分离 |
| NOPE 样本空间下界与 Forrelation 查询下界（arXiv:2604.07639v2） | `QuantumMachineLearning.Papers.MassiveData26` | NOPE 模型与资源算术、化为有界查询树的 NOPE 模拟器、动态 NOPE、Forrelation 查询下界、态草图、层级数据与流式程序、源定理的陈述库 |
| 从实验中学习（arXiv:2112.00778v1） | `QuantumMachineLearning.Papers.LearningExperiments21` | 过程学习器及其样本下界、主成分预测任务、记忆学习树、隐符号 Pauli 备选假设、定理 1–3 的陈述库 |
| 信息界（arXiv:2101.02464v2） | `QuantumMachineLearning.Papers.InformationBounds21` | 成对 Bell 实验的 Born 律、两拷贝幅度估计、Pauli 估计器与拷贝数、可测自适应转录、点函数识别、定理 1–3 的陈述库 |
| 共享拷贝块上的检验（arXiv:2011.10908v1） | `QuantumMachineLearning.Papers.ImprovedQuantumData20` | 拷贝块检验、成对假设选择、子集阈值探针、离线阈值判定、自适应阈值搜索及其输出律 |
| 四个概念模块 | `QuantumMachineLearning.Concepts` | 全变差作为单侧亏量、格点球与锥噪声界、有理核特征、变换的秩界 |

各模块核验的内容与未形式化的边界见[形式化笔记](docs/formalization.md)。

## 构建

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录执行：

```sh
lake exe get_cache
lake build
```

`lake exe get_cache` 是 [Qatlib](https://github.com/quantum-atlas-ai/qatlib) 提供的脚本，按 `lake-manifest.json` 锁定的提交取回 Mathlib、Physlib 与 Qatlib 的预编译产物。

`lake build` 编译库 `QuantumMachineLearning` 和 `verification/` 下的严格消费者。两个目标都以 `warningAsError = true` 编译。`AxiomAudit` 在编译期检查库内每条定理的公理依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 依赖

依赖公开库 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)，提交由 `lake-manifest.json` 锁定；Qatlib 带来 Mathlib 与 Physlib `v4.35.0`，另有两个模块直接 import Physlib 的 `QuantumInfo`。Lean 为 `v4.35.0`。

## 许可与来源

[Apache-2.0](./LICENSE)。代码来源见 [NOTICE](./NOTICE)。
