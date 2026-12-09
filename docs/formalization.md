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
| `AlignedDiscreteLogLearning` | 13 | 特征披露下的学习分离：披露模型、群模型、训练转录、总体准确率、量子恢复 |
| `QuantumParameterGeneration` | 69 | 量子参数生成：计数层与精度障碍、积自旋核、配对采样的置信证书 |
| `ExtremalForrelationStream` | 11 | 极端 Forrelation 的经典流式空间复杂度 |
| `ThermalSamplingAdvantage` | 3 | 随机带标签热态采样的条件态误差 |
| `ShortPath` | 9 | 截断势、固定时钟与稀疏图分离 |
| `Papers.MassiveData26` | 236 | NOPE 样本空间下界、Forrelation 查询下界与态草图（arXiv:2604.07639v2） |
| `Papers.LearningExperiments21` | 64 | 从实验中学习的样本下界、主成分预测与记忆学习树（arXiv:2112.00778v1） |
| `Papers.InformationBounds21` | 41 | 噪声量子实验的信息界：Bell 实验、Pauli 估计器与可测自适应转录（arXiv:2101.02464v2） |
| `Papers.ImprovedQuantumData20` | 7 | 共享拷贝块上的检验与阈值搜索（arXiv:2011.10908v1） |
| `Concepts` | 4 | 全变差亏量、锥噪声界、有理核特征、变换的秩界 |

前七个单元在 `verification/QuantumMachineLearningTests/` 下各有对应的严格消费者，直接调用主定理并以固定实例核对陈述可被外部使用。后六个单元各有一个严格消费者；其中 `PathIQPTraining` 的消费者是 `PathIQPTrainingRegression`，其余五个由 `Consumer` 结尾的文件承担。

后十行是第二批。54 个严格消费者同样在 `verification/QuantumMachineLearningTests/` 下：45 个文件以 `QuantumParameterGeneration` 或 `QPG` 开头，`AlignedDiscreteLogLearning` 有 `AlignedDiscreteLogLearningConsumer` 与 `AlignedDiscreteLogLearningRegression`，四个论文单元共用 `QMLAdvantagePapersConsumer`，其余三个单元各有一个消费者文件（`ExtremalForrelationStream`、`ShortPathConsumer`、`ThermalConditionalStateRegression`）。三个 `Papers` 单元的 `Statements`、`SourceStatements` 是源定理的陈述库，记录文献中的定理而不是证明它们。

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

### `AlignedDiscreteLogLearning`

特征披露下学习分离的形式化接口。

- **披露模型与预测博弈**：`Disclosure` 固定三档两位披露、真实标签和隐藏头，证明有限枚举下的理想上界、可达性和混合计数恒等式。`Hardness`、`RandomizedHardness` 证明在独立预测硬币下，真实准确率超出 `1/2` 的部分恰等于真实与理想接受概率之差，并可选择原区分器或其补器使预测超额准确率等于该差的绝对值。
- **群模型与硬位**：`GroupModel` 固定奇素数乘法群、均匀指数到密文的等价及真实与理想硬位挑战；`ExponentFairness` 把均匀指数分解为独立的公平半指数位与剩余低位；`LiuHardBit` 给出 Liu 的一基指数约定、乘以 `g⁻¹` 的移位，以及低半区间位与高半区间位互补的表示桥。
- **训练与准确率**：`Training`、`RealTraining` 把真实指数—密文训练分布连接到隐藏头识别失败概率；`Accuracy` 给出理想总体准确率公式、任意独立侧信息下的 Bayes 上界、真实测试分布桥和三档精确总体准确率；`Validation` 给出固定预测器在独立新测试上的 Hoeffding 尾界。
- **概率与机器模型**：`Probability` 给出独立有限分布、pushforward 和事件概率的接口，以及四坐标混合分布的精确望远镜分解与误差界；`ClassicalModel` 用带公平硬币的图灵机定义统一随机 Boolean 算法，固定共同的多项式停机预算。
- **量子恢复**：`QuantumRecovery` 复用公开库的联合离散对数解码器，给出放大成功率和采样、后处理计数。
- **边界**：没有固定群元素与训练状态的规范比特编码，没有从平均离散对数困难性到位硬性的 Blum–Micali 归约，没有真实测试与独立理想测试之间的完整计算混合，也没有从实际群元素输入到量子线路的完整执行闭包。`LiuHardBit` 不证明 Blum–Micali 归约，`Validation` 不代替未知学习器的密码学混合归约。

### `QuantumParameterGeneration`

- **计数层与精度障碍**：`Accuracy` 把“经典参数向量的可生成数目不超过测量结果数”这一计数界转成精度障碍：目标两两互斥时，覆盖每个目标所需的生成向量数不少于目标数，结果数目预算小于目标族时总有目标不可达。`Construction`、`EnumCover`、`Counting`、`ExplicitLaw`、`Packing`、`SparseCover`、`Estimation`、`Sampling`、`Readout` 属于同一构造与计数层。
- **积自旋核与记录律**：`PairSpinKernel` 给出完整记录上独立的相关配对密度，`ProductSpinKernel` 给出积自旋密度内积与原始记录质量的误差，`PairRecordSampling` 给出完整记录律及其实际配对矩，`PairGramCertificate` 给出显式的矩形 Gram 证书，`ShiftedTail` 给出有限均匀记录律的平移二阶矩下尾。
- **配对采样的置信证书**：`PairAcquisitionTrace` 给出序贯前缀暴露及其获取账本；`PairEligiblePolicy`、`PairFinitePolicy`、`PairIntegerPayloadPolicy` 给出可选的合法前缀候选与有限的首个可行策略；`PairRankedAcquisition`、`PairRankedPolicy`、`PairFallibleAcquisition` 给出带显式评估失败的排序载荷与可失败获取；`PairCertifiedArithmetic`、`PairCertifiedSampling`、`PairCheckedPipeline` 给出排序字节返回边界上的实际算术、组合物理证书下的构造性记录采样，以及带检验的字节与具体可行性。
- **算术与编码**：`PairRationalRadius`、`PairLogBounds`、`PairIntegerIntervals`、`PairSimplexRounding` 给出整数平方根舍入与向外的有理收敛半径、精确有理对数包络、可执行的有理区间和四格最大余数舍入；`PairDyadicPayload`、`PairPayloadBytes`、`PairIntegerRecord`、`PairParityDecoder` 给出二进四格配对载荷、39 位行的字节编解码与每个原始记录位的奇偶重编码。
- **物理可行性**：`PairPhysicalConfidence`、`PairPhysicalFeasibility`、`PairPhysicalVertices` 给出物理不确定集、源配对盒的具体可行性见证与源半盒的有限物理顶点。
- **分离与障碍**：`ProductTargetTV`、`TwoBiasProductTV`、`TranslatedCenterTV` 给出消去公共坐标后的有限 TV 分离、两种符号概率下的有限 TV 和平移律的一致中心；`PairCorrelationObstruction` 给出不可见配对相关造成的精确拟合障碍；`SpinMomentObstruction`、`SpinBoxCertificate` 给出用单一幅值拟合异质均值的认证障碍与异质积自旋源的精确盒子证书。
- **其他结论**：`BayesTransfer` 的公共源二元预测风险，`IntervalRegret` 的坐标盒证书，`EmpiricalMissingMass` 的经验 `ℓ₁` 误差精确分解，`UpstreamConcentration` 对公开库经验 `ℓ₁` 集中定理的消费，`PackedProductRandomBits` 中归约的二进原子迫使公平比特指数有界，`ParityPreparation` 的奇偶记录基置换与 `H`、`Ry` 积振幅，`AnsatzLipschitz`、`LoadingLipschitz` 的 Lipschitz 传输，以及 `KernelDiagnostics` 的四个模块。
- **边界**：各结论限于模块注释里写明的有限模型，包括有限总体、显式有限顶点与固定精度的有理算术。`QuantumParameterGeneration.Dequantization`、`ClassicalSim`、`ShotComplexity`、`PipelineCost`、`Incompressibility`、`Anticoncentration`、`Moments`、`Born` 的结论范围以各自的模块注释为准。

### `ExtremalForrelationStream`

- `Recovery`：`exactTwoBitRecovery` 对每个维度、种子与完整排列，证明两位模三机器精确恢复种子的符号位。
- `Upper`：`oneBitRandomOrderBound` 对每个 `m ≥ 3` 及任意一位机器给出 `32 * wins ≤ 21 * card Trial`，`oneBitRandomOrder` 由此满足严格阈值 `2/3`。
- `Calibration`：`calibrated_one_pass` 在固定校准试验及标签偏移后，对独立、均匀的新试验给出一遍两位机器的 `3/4` 成功率下界。
- `Witness`：`fivePass_eval` 与 `fivePass_m2` 核验维度二的一位程序在各遍任意完整排列下扫描五遍，成功率恰为 `11/16`。
- **边界**：两个谓词由 `Model` 逐字节固定，结论只针对这个冻结模型。

### `ThermalSamplingAdvantage`

- `ConditionalState`：`conditional_traceNorm_sum_le` 给出按原生权重加权的条件原始误差不超过 `4e`，`endpoint_event_mass_le` 给出原生事件质量不超过理想事件质量加 `e`，`conditional_bad_mass_le` 给出原始条件误差超过 `t` 的质量不超过 `4e / t`，`native_target_bad_mass_le` 给出精度 `ε` 下的目标坏质量界。
- `CQMatrix`：`cqMatrix`、`cqMatrix_posSemidef`、`cqMatrix_trace` 给出合法的完整 CQ 密度矩阵，`cqError_eq_matrix` 给出 `e` 恰为完整 CQ 矩阵差范数的一半，`full_matrix_budget_transfer` 由完整矩阵误差得到同一精度结论。
- `PathGrouping`：`successfulEndpoint_value` 保留完整的带符号计数记录，`groupedSource`、`groupedSource_block` 给出按标签分组后的归一化纤维密度及其精确的非归一化矩阵恒等式，`grouping_bad_mass_le` 给出路径到标签的失败损失 `8 / ε`。
- **边界**：模型不含精度字段，误差以原始 `Matrix.traceNorm` 与非归一块迹范数之和的一半计量。

### `ShortPath`

- `Potential`：`fixedCode_floor` 验证合法猜测的离散截断势，`compareFlag_involutive`、`uniformBlock_eq` 给出比较块，`compiled_diagonal` 控制整态平方 `ℓ²` 误差。
- `Clock`：`paddedLoop_eq` 与 `public_binary_clock` 给出固定时钟，`fixed_restarts` 由逐次漏报与完整事件误差推出至少 `2/3` 成功。
- `Completion`：`fixed_degree_separation` 以实际独立边法则、平衡切分计数和孤立边方差证明中心化及原始阈值的稀疏图分离，`exp_failure_le_inverse` 把指数失败项控制在逆规模之内。

### `Papers.MassiveData26`

形式化 arXiv:2604.07639v2 中的模型与中间结果，共 236 个模块。

- **NOPE 模型与资源算术**：`Model` 定义 NOPE 任务、随机机器（时间非齐次分支程序的有限混合）及其样本复杂度 `M` 与空间 `S`，不假设任何硬度结论；`NoisyEncoding` 证明引理 E.41；`ResourceArithmetic` 证明初等数值比较；`DistributionalSampleSpace`、`SampleSpaceTransfer`、`SimulationSourceLower`、`SimulationSampleSpace` 给出样本空间下界及其显式数值假设。
- **NOPE 模拟器**（`Simulation*`，39 个模块）：把带封顶的模拟器（算法 3）的执行、耦合与记账写成有限随机决策树，含偏置行求和、固定地址正确性、查询计费与终止概率。
- **动态 NOPE**（`DynamicNOPE*`，13 个模块）：黑板协议的条件律、最优延拓及其有界黑板记忆、单遍执行、随机与轮转流的次序、单块与重复块下界、XOR 界与学习界。
- **Forrelation 查询下界**（`Forrelation*`，65 个模块）：Tal 归纳中的节点、深度区间与分组 Fourier 估计；插值多项式的 Gauss 分部积分、核的各阶导数与路径计数；编号相位 oracle 上的干涉仪及其二进制线路编译；以及有限 Yao 下界与平衡硬先验（`FiniteYao`、`BalancedHardPrior`、`QueryHardPrior`、`ForrelationTalBalancedPrior`）。
- **态草图**（`StateSketch*`，66 个模块）：`arcsin / 2` 的奇多项式逼近及其 real-QSVT 消费者、相位敏感解码、受控 Pauli 奇偶相位、嵌套 CPP 编译、采样正弦词与嵌套输出律、样本与失败预算。
- **层级数据、流与差异度**：`Hierarchical*`（9 个模块）、`StreamingBlock*`、`CorrelatedQuery*`、`DiscrepancyTensor`、`WeightedDiscrepancy`、`GrothendieckBound`、`LowDiscrepancyBlockLaw`。
- **源定理的陈述库**：`SourceStatements` 里以 `_statement` 结尾的定义记录定理 E.2、F.11、F.21 与引理 E.39。它们不是公理，也没有在该模块中证明；导入该文件不会得到任何量子优势结论作为 Lean 定理。

### `Papers.LearningExperiments21`

形式化 arXiv:2112.00778v1 中的模型与中间结果，共 64 个模块。

- **过程学习器**（`Process*`，21 个模块）：二比特门模型下的过程学习线路、固定记录候选间的假设检验、由比较候选预测得到的置信放大、有限过程网与乘积输入上的分离，以及精度和置信度对查询数的依赖。
- **主成分预测**（`Pca*`，16 个模块）：两份硬 PCA 态、Haar 纯态矩与复 Gauss 坐标矩、Born 似然与重叠矩的转移、主成分预测的样本下界与带谱隙承诺的上界、虚拟冷却估计。
- **记忆学习树**（`Memory*`，11 个模块）：带非归一量子记忆的有限自适应学习树、树边上的 Pauli 平均与例外边计数、保留路径上的迹范数累积与剪枝路径总变差。
- **定理 1 的常规下界**：`ConventionalSampleBound`、`ConstantProcessLowerBound`、`MeasurableConstantProcessLowerBound`、`ObservableAdvantage`、`ObservableBellBasis`、`ObservableMagnitude`。
- **附录 D.3**：`MaskedLikelihood`、`ConventionalPauliLearning`、`PauliOverlap`、`PauliLastCopyReveal` 给出隐符号 Pauli 备选假设的似然界。
- **源定理的陈述库**：`Statements` 记录 Huang 等《Quantum advantage in learning from experiments》的定理 1–3。它们不是公理，也没有在该模块中证明。

### `Papers.InformationBounds21`

形式化 arXiv:2101.02464v2 中的模型与中间结果，共 41 个模块。

- **Bell 实验与两拷贝读出**：`BellExperiment`、`BellReadoutCircuit`、`BellWordReadout`、`SinglePairBell`、`TwoCopyReadout`、`SequentialBorn`、`SequentialProjections`。
- **Pauli 估计器**：`MagnitudeEstimation`、`SignedPauliEstimate`、`PauliCopyCount`、`MajorityProjector`、`CoherentMajorityReadout`、`SignReadoutTail`、`JointSignReadout`。
- **可测自适应转录**（`Measurable*`，11 个模块）：可测自适应转录与 Born 核、可测 POVM 的有限分划、可测 Pauli 过程及可测情形下的拷贝下界。
- **学习与查询**：`PointLearning`、`PackedQuantumPrediction`、`QuantumPackingQueryBound`、`WorstCasePauliLowerBound`、`PauliDepolarization` 与 `Countable*`。
- **平均情形比较**：`AverageCaseSimulation`、`BoundedClassComparison`、`BoundedPredictionClass`、`FinitePredictionCover`、`FiniteTrainingRisk`、`PhysicalAverageCaseComparison`、`LocalQueryMarginal`。
- **源定理的陈述库**：`Statements` 记录 Huang 等《Information-theoretic bounds on quantum advantage in machine learning》的定理 1–3。它们不是公理，也没有在该模块中证明。

### `Papers.ImprovedQuantumData20`

形式化 arXiv:2011.10908v1 第 4.1、5.1 节用到的检验，共 7 个模块。`CopyEventTests` 给出单个共享拷贝块上的经验检验，`HypothesisComparison`、`HypothesisCompatibility` 给出成对假设选择与候选的拷贝块相容性检验，`SubsetThresholdProbe` 给出子集阈值查询的计数测量，`ThresholdDecision` 给出由效应和的预解式作出的离线阈值判定，`ThresholdSearch`、`ThresholdSearchOutputLaw` 给出带新鲜子集检验的自适应搜索及其输出律。

### `Concepts`

- `Probability.PositiveDeficit`：`half_abs_mass_sub_eq_positive_deficit`，两个有限概率律的归一化质量之绝对差之和的一半，等于正亏量之和。
- `QuantumCircuit.ConeNoiseBounds`：`ball2_card_le` 给出格点球至多与其外包正方形同势；`pow_one_sub_le`、`pow_one_sub_anti_mono` 给出单位区间内标量的幂随指数不增。
- `QuantumKernelDiagnostics.RationalFeatures`：`kern_eq_phiIP` 给出平方内积多项式等于其张量特征展开，`f_in_RKHS` 给出带符号平方目标等于显式特征的线性泛函，`constant_map_cannot_realize` 给出没有常值有理函数能在所有输入上实现带符号平方目标。
- `TensorRank.TransformBounds`：`schmidtRank_le_min_card`、`schmidtRank_le_two_pow_min` 给出系数矩阵的秩不超过两个有限坐标维数中的较小者，两比特寄存器时不超过 `2 ^ min a b`；`rank_sum_transform_finset_le`、`rank_sum_transform_le` 给出局部矩阵变换的有限和使秩至多增加项数。

## 单模块单元的边界

这些模块的注释明确写出了未形式化的范围：

- `AdaptiveQuantumGpCertification.TwoPointCertificate`：`A = K + s I` 下一个保真度对的精确有理恒等式，对称族的后期望为零、方差为 `a / (2 + a)`。不含 Bernoulli 尾界、可选停止，也不含对所有合法核的一致保证。
- `DenseSqRegression.BlockFamily`：两个引用算法的多项式在两个抽取族上的整数算术。不重构复矩阵，不证明通信归约，也不闭合 `κ_F²` 与 `κ_F⁴` 之间的差距。
- `HypergraphSbmLabelRecovery.SmallestLikelihood`：`n = 4`、`q = 3` 实例上的整数分子、严格最大似然集、`S_3` 标签对称和对最后顶点求和后的消失。不含大 `n` 弱恢复、Kikuchi 读出或量子加速。
- `QuantumReservoirMemoryLearning.FiniteSampleSeparation`：固定输入词 `(1, 1, −1, −1)` 与坐标更新 `x ↦ (x + u) / 2` 上的精确有理恒等式：归一化损失为 `3/28` 与 `27/28`，平方相关为 `25/28` 与 `1/28`。不含完全正性、有限 shot 噪声、无穷过去滤波或一致风险界。
- `TrainabilityConcentration.NormalizedWeight`：总质量为一的非负有理权重上的 `E[(μ̂ − μ)²] = σ²/N`、`E‖a − u‖² = σ²/(Nμ²)`，以及在阈值 `k² / N` 处的中心化常数 8 尾界。原子不是一般概率空间。
- `PathIQPTraining`：对任意长度路径的每条边，两个单体矩之积与相邻两体矩之比等于该边余弦坐标的平方，并由此精确恢复边坐标。不含 Hilbert 空间上的 Born 桥接、站点恢复、误差界或任何可训练性断言。
