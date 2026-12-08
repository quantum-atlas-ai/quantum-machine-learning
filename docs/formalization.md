# 形式化笔记

本页概述库 `QuantumMachineLearning` 已由 Lean 内核核验的结论，以及各结论所在的模块。证明正文见源码文件的模块注释；解析推导、数值复核记录与论文另行维护，不在本仓。模块注释里出现的定理号、引理号和轮次号是内部研究稿的编号，这些研究稿不随本仓发布。

全文的 Lean 定理只依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`。`verification/QuantumMachineLearningTests/AxiomAudit.lean` 在编译期逐条检查库内每条定理的公理依赖，出现其他公理即构建失败。

## 概览

| 单元 | 模块数 | 主题 |
| --- | --- | --- |
| `FiniteShotQuantumExpertRouting` | 26 | 二元测量路由器的有限测量停止规则、上界与下界 |
| `FiniteShotRoutingRiskCalibration` | 41 | 有限校准资源下的风险校准与临界下界 |
| `HybridExpertFusionSampleComplexity` | 20 | 共享专家与配对路由融合的样本复杂度 |
| `HybridNeuralEncoderGeneralization` | 21 | 混合量子–经典编码器的泛化与下界 |
| `NoncommutingReuploadEncoderGeneralization` | 59 | 非对易数据重上传编码器的风险、容量与梯度 |
| `SoftExpertFusionSharedCapacity` | 31 | 软专家融合的共享容量与泛化 |
| `QuantumBoltzmannTraining` | 33 | 量子玻尔兹曼机训练保证的各个核心 |
| `AdaptiveQuantumGpCertification` | 1 | 两点正则化后验收敛 |
| `DenseSqRegression` | 1 | 两个 SQ 回归单项式的整数参数 |
| `HypergraphSbmLabelRecovery` | 1 | 最小非平凡超图随机块模型的单边似然证书 |
| `QuantumReservoirMemoryLearning` | 1 | 记忆任务与乘积任务损失的有限样本分离 |
| `TrainabilityConcentration` | 1 | 有限原子空间上的中心化常数 8 尾界 |
| `PathIQPTraining` | 1 | 路径 IQP 的局部矩与精确边恢复 |

前七个单元在 `verification/QuantumMachineLearningTests/` 下各有对应的严格消费者，直接调用主定理并以固定实例核对陈述可被外部使用。后六个单元各有一个严格消费者；其中 `PathIQPTraining` 的消费者是 `PathIQPTrainingRegression`，其余五个由 `Consumer` 结尾的文件承担。

## 各单元核验的内容

以下按模块列出核验内容，条目取自模块自己的标题与注释。

### `FiniteShotQuantumExpertRouting`

- **停止规则与记录**：`StoppedTranscript`、`DyadicStopping`、`ScheduledStopping`、`ScheduledRecord`、`LinearCalibration` 给出二元测量路由器的 dyadic 阈值规则、按预先指定日程的执行规则和停止转录；输出与收费只依赖实际读取的前缀。
- **速率先理**：`DyadicRateAlgebra`、`RateIngredients`、`MarginIntegration`、`StageConcentration`、`FullRecordRouting` 在同一独立记录上给出阶段到达率、尾积分与浓度。
- **上界**：`PopulationRouting`、`LinearPopulation`、`CriticalPopulation`、`CriticalFrontier`、`CriticalFixedShots`、`CriticalAllocation`、`BudgetCalibration`、`HiddenCritical` 给出有限总体上的总体风险与测量预算幂次、临界与超临界区域的界，以及同时满足平均预算和逐输入上限的停止阶段。
- **下界**：`RoutingTesting`、`RandomizedTesting`、`RarePopulationLower`、`RareWorldRates`、`GlobalRoutingLower`、`HiddenCriticalLower` 给出相反 Bernoulli 实例的二点检验下界和稀有输入路由世界的指数下界。
- **实现**：`DiagonalShot`、`ExponentialTesting` 给出对角量子比特上的一次测量 oracle（逐结果 Born 概率与独立记录的乘积律）和带实际自适应 shot 成本的指数检验。

### `FiniteShotRoutingRiskCalibration`

- **同一记录上的审查**：`SequentialAudit`、`PopulationAudit`、`BlockConfidence`、`CalibrationBlock`、`MedianReport`、`ReferenceCharge` 给出错误同意与未决行尾概率、校准块的乘法置信界与中位数放大。
- **参考日程与计费**：`ReferenceSchedule`、`ReferencePhases`、`ScheduleLaw`、`ScaleWindowEntropy`、`DyadicWindowCount`、`FixedTailRate`、`TestingResources` 给出双端整数日程的三个区间、临界窗口的计数与固定尾类的费用。
- **逐地址测量树与全局下界**：`AuxiliaryTree`、`AddressedRecord`、`GlobalAccess`、`GlobalPriorAudit`、`GlobalCritical`、`GlobalWindowLower`、`GlobalWindowPrefix`、`HiddenOccupancy`、`HiddenTailLaws`、`LowerPopulation`、`LowerFrontier`、`CriticalBudget`、`CriticalSpending` 把选址、位结果和报告放进同一棵自适应树，并在固定尾类下给出临界下界。
- **一般输入律**：`MeasureAudit`、`MeasureMargin`、`RowMixture`、`PhysicalMenu`、`PrecisionFrontier` 把任意可测输入上的价格与方向压缩成有限可观测行，并给出三种深度精度。
- **部署菜单**：`DeploymentMenu`、`KnownTailMenu`、`MenuSelection`、`MenuConcentration`、`MenuInterval`、`MenuOraclePlan`、`MenuOracleComparison`、`ObservedMenu`、`SharedMenuRow`、`PriorProtocol` 给出从有限共享记录菜单中选择可行成员、同时置信、与已知尾规则比较，以及只依赖可观测字段的投影。

### `HybridExpertFusionSampleComplexity`

- **有限符号专家**：`FiniteSignFusion`、`IndependentCountMoments`、`SaturationLower`、`RegionalSignLower` 给出公平标签下的常数总体风险、经验最优差距的符号计数表示、二阶与四阶矩以及饱和下界。
- **分配**：`OverlapAllocationLower`、`OverlapAllocationDual`、`OverlapQuadratic`、`OverlapProfileCapacity`、`OverlapStrataLedger`、`OverlapGeometric`、`OverlapContinuousScale` 给出可行重叠分配的刻画、对偶证书、二次最优性与容量曲线。
- **统计上界**：`FixedRoutingUpper`、`FiniteRouterSelection`、`LayeredRoutingUpper`、`OverlapStatisticalUpper`、`OverlapIncidenceSignature`、`FiniteGapConfidence` 给出固定路由、同样本选择路由、分层与任意重叠有限专家的高概率泛化界。
- **下界与实现**：`ContinuousAddressReadout`、`ContinuousOverlapLower`、`PhysicalSignReadout` 给出连续地址译码、有限律风险下界和单量子比特共享专家的实现。

### `HybridNeuralEncoderGeneralization`

- **有限覆盖与反例**：`DirectionalCover`、`HybridProductCover`、`TrainingOnlyObstruction` 给出割线合成、联合乘积覆盖定理，以及训练风险为零而总体风险至少 `1 − N/m` 的编码器反例。
- **证书与包络**：`CertificateSelection`、`EnvelopeTail`、`EnvelopeCertificate`、`ChannelTelescoping`、`JointReadoutApproximation` 给出预声明证书族的同时选择、经验包络和 CPTP 槽替换误差。
- **产品态与覆盖计数**：`ProductEncoding`、`ProductWirePerturbation`、`PermutationTrace`、`ProductNetCertificate`、`LayerwiseClassicalCover`、`ParameterBallCover` 给出物理产品态、单线迹范数扰动、排列换位不等式、逐层扰动与参数球覆盖。
- **得分类复杂度**：`ControlledFourier`、`FourierScoreComplexity`、`SignedScoreComplexity`、`SignedWalkLower`、`CoupledScoreLower` 给出受控旋转的 Fourier 质量、Rademacher 上界与匹配下界。
- **固定读出**：`FixedReadoutControl`、`FixedReadoutLower` 给出固定门与读出下控制编码器的增益和样本复杂度下界。

### `NoncommutingReuploadEncoderGeneralization`

- **重叠与门序**：`ConditionalOverlap`、`CoherentOverlap`、`CoherentOrders`、`CoherentRegister`、`CoherentSpectrum`、`CoherentWitness`、`CoherentCapacity`、`CommutatorCapacity`、`GateOrder`、`MeasuredCommutator` 给出条件态重叠的分解、相干 ZZ 两种门序的干涉、容量与测量交换子。
- **信道与支撑**：`KrausSupport`、`LocalChannel`、`LocalSupportBound`、`SupportedUpload`、`PhysicalLayout`、`ResetChannel`、`ResetBank`、`RegisterCopy`、`RegisterReadout`、`ResetEntanglement` 给出局部 Kraus 支撑、信道范数、复位–复制信道及其纠缠性。
- **风险与收缩**：`FiniteRisk`、`FiniteConfidence`、`FiniteSymmetrization`、`ScalarContraction`、`AbsoluteContraction`、`LossContraction`、`LocalPopulation`、`PhysicalRisk`、`SeparableRisk`、`MeasuredRisk`、`MeasuredLaw`、`MeasuredReluRisk`、`OneHotRisk`、`AffineRisk`、`NonlinearRisk` 给出有限总体上的样本符号收缩、期望风险与置信上尾。
- **Fourier 与出现角**：`UploadModes`、`UploadOperators`、`UploadLayer`、`CircuitMass`、`OccurrenceWords`、`OccurrenceTrig`、`OccurrenceAlgebra`、`OccurrenceComplexity`、`NonlinearFourier`、`NonlinearPhases`、`SymbolicReadout`、`BornRegister`、`BornCapacity` 给出上传层的 Fourier 算符、出现角到仿射输入的统计转移和 Heisenberg 读出的多项式表示。
- **端点、复位与梯度**：`ResetCapacity`、`ResetEndpoints`、`ResetRiskWitness`、`SameResetFamily`、`DenseResetFamily`、`WholeResetScore`、`PreparationPacking`、`StrongGradient`、`PhysicalReadout`、`ReluAngles`、`DiamondAdjoint` 给出复位线路类的两侧容量、状态覆盖数、强耦合输入处的导数和 Heisenberg 扰动的菱形范数放大。

### `SoftExpertFusionSharedCapacity`

- **Walsh 矩与签名**：`WalshMoments`、`CubicWalsh`、`DensityBound`、`MarkedWidth`、`MarkedFibers`、`RandomMarks`、`InteractionSupport`、`SupportSigning`、`SoftWitness` 给出 Parseval 二阶矩、四阶矩上界、稀疏混阶多项式的一阶绝对矩下界和固定签名。
- **复杂度比较**：`LinearFusion`、`AffineGap`、`PopulationCapacity`、`EmpiricalDensity`、`OptimalDensity`、`ObservationQuantization`、`WidthStability`、`LabelledUpper`、`FairSignTail`、`BinnedSampling`、`FiniteAffineLaw` 给出经验 Rademacher 复杂度与融合列范数的双向比较和固定置信下界。
- **一般输入律**：`MeasurePopulation`、`MeasureAffine`、`MeasureAffineTail` 把两个风险定理接到任意可测输入空间。
- **软门交换**：`GateEndpoints`、`GateSwap`、`GateSwapQubit`、`GateSwapProfile`、`GateSwapScale`、`GateSwapConfidence`、`GateSwapSeparation`、`SampleSaving` 给出两种严格软门的可观测边缘相同、交换后的分离尺度和样本节省。

### `QuantumBoltzmannTraining`

- **交换情形与坐标下降**：`ClassicalCalibration`、`ClassicalCoordinateDescent`、`BiasedCoordinateDescent`、`ShadowConcentration`、`PositivePhaseFamily`、`KuboMoriScalar`、`CutwidthScalar`、`ValleyScalar`、`OperatorSteps`、`HiddenUnitSlice` 给出指数族校准恒等式、带偏 oracle 的 Gauss–Southwell 坐标下降、矩估计的集中与联合界，以及若干标量核心。
- **带偏 SGD 与正则化**：`RecursiveRegularisation`、`BiasedSGDStep`、`BiasedSGDIter` 给出一步不等式 (40.2) 及其两阶段迭代。
- **核验与证书**：`CertificateThreshold`、`CertificateTrigger`、`CertificateProbability`、`SeparableBandBisection`、`SweepFuel` 给出核验阈值的可靠性、触发链与概率面。
- **Lyapunov 论证**：`PotentialLyapunov`、`LyapBounds`、`LyapSteps`、`LyapEndToEnd`、`LyapRandomized` 给出势能–超额两方向、限幅保守步、端到端 `theorem_69_1` 和随机遍收缩核心。
- **模型、Hessian 界与反例**：`QbmLossModel`、`HessianBounds`、`HessianBoundsMatrix`、`LowerBoundDiagonal`、`SignedDriftCounterexample`、`StationaryRisk`、`AuditScalar`、`AuditHardnessScalar`、`FreeStateScalar`、`QsvtLedgerScalar` 给出 Pauli–Gibbs 模型的算子事实、由逐点 Hessian 界推出下降引理与强凸下界、对角实例的命中时间下界、带符号漂移反例、次优驻点的精确证书，以及审计与自由态的标量核心。

## 单模块单元的边界

这些模块的注释明确写出了未形式化的范围：

- `AdaptiveQuantumGpCertification.TwoPointCertificate`：`A = K + s I` 下一个保真度对的精确有理恒等式，对称族的后期望为零、方差为 `a / (2 + a)`。不含 Bernoulli 尾界、可选停止，也不含对所有合法核的一致保证。
- `DenseSqRegression.BlockFamily`：两个引用算法的多项式在两个抽取族上的整数算术。不重构复矩阵，不证明通信归约，也不闭合 `κ_F²` 与 `κ_F⁴` 之间的差距。
- `HypergraphSbmLabelRecovery.SmallestLikelihood`：`n = 4`、`q = 3` 实例上的整数分子、严格最大似然集、`S_3` 标签对称和对最后顶点求和后的消失。不含大 `n` 弱恢复、Kikuchi 读出或量子加速。
- `QuantumReservoirMemoryLearning.FiniteSampleSeparation`：固定输入词 `(1, 1, −1, −1)` 与坐标更新 `x ↦ (x + u) / 2` 上的精确有理恒等式：归一化损失为 `3/28` 与 `27/28`，平方相关为 `25/28` 与 `1/28`。不含完全正性、有限 shot 噪声、无穷过去滤波或一致风险界。
- `TrainabilityConcentration.NormalizedWeight`：总质量为一的非负有理权重上的 `E[(μ̂ − μ)²] = σ²/N`、`E‖a − u‖² = σ²/(Nμ²)`，以及在阈值 `k² / N` 处的中心化常数 8 尾界。原子不是一般概率空间。
- `PathIQPTraining`：对任意长度路径的每条边，两个单体矩之积与相邻两体矩之比等于该边余弦坐标的平方，并由此精确恢复边坐标。不含 Hilbert 空间上的 Born 桥接、站点恢复、误差界或任何可训练性断言。
