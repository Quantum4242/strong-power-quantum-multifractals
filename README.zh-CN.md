# 强积图的量子概率多重分形与对数时间信息尺度

[English](README.md) · [中文论文 PDF](manuscript/paper-zh.pdf) · [English PDF](manuscript/paper-en.pdf) · [形式化与复现](lean/README.md) · [定理认证表](manuscript/CERTIFICATION-MAP.md)

本文研究固定有限连通简单图的强积上的连续时间邻接量子行走，将乘法谱简并、长期平均位置概率和有限时间内的信息尺度联系起来。

主要成果：

1. 无限 Cesàro 平均概率的精确共享相位表示，包括相干零能量项。
2. 对所有初始顶点一致的长时非均匀性、正阶 Rényi 维数以及由乘法谱秩决定的回返概率渐近。
3. 四环强积的完整符号 Hausdorff 奇异性谱 \(f(a)=a\)，其中 \(0\le a\le1\)，区间之外的局部维数水平集为空。
4. 接近均匀分布的锐重叠渐近，以及固定哈密顿量范数时位置统计与量子信息的高斯对数时间过渡。
5. 两类普通匹配修改图具有相同的概率尺度谱，但四种均匀混合性质恰好相反。

![四环强积图概率与维数](manuscript/figures/strong-power-probability-zh.svg)

这里的局部维数由强积坐标提供的符号度量定义，不是通过邻接矩阵图像拟合欧氏分形维数。本文不声称解决所有图的均匀混合分类，也不声称首次发现量子行走分形。

## 材料

- [中文论文正文](manuscript/PAPER.zh-CN.md)、[英文正文](manuscript/PAPER.en.md)、TeX 源文件及中英矢量图。
- 补充 A：[乘法去相干](strong-power-probability/MULTIPLICATIVE-DEPHASING.md)；B：[有限观测时间](finite-observation/LOG-TIME-CROSSOVER.md)；C：[纠缠信息](entanglement/ENTANGLEMENT-CROSSOVER.md)；D：[可观测秩与均匀重叠](phase-information/OBSERVABLE-RANK-AND-OVERLAP.md)；E：[匹配耦合及稳定性](coupling-stability/COUPLING-STABILITY.md)。
- [完整形式化源码及指南](lean/README.md)。
- [独立清洁复验记录](verification/CI-REPORT.md)、[公理审计](verification/AXIOMS.txt)、[源码、编译及内核记录](verification/BUILD-AND-CHECK.tsv)。

**认证结果：** 332/332 个锁定源文件（331 个研究模块和一个复用模块）全部通过 SHA256 校验、从空产物编译与官方内核独立复核。1,299 项项目公理审计（1,294 项研究报告、5 项复用模块报告）以及另行认证的 2 项外部 Matveev 定理公理审计均仅使用标准公理。论文七项编号主定理与四环符号奇异性谱的形式化范围详见认证表，其他补充结论保留各自的解析或计算证据标签。

本文为研究预印本，尚非同行评审成果。文末 AI 声明记录独立研究者研究方向指导及与 GPT-6.3 Astra、ChatGPT Dot 的协作。

## 复现

Linux x86-64 环境下执行 `bash lean/clean-replay.sh`，脚本使用锁定的 Lean、Mathlib 与外部 Matveev 依赖。计算复核和绘图详见[复现指南](REPRODUCE.md)。执行 `sha256sum -c SHA256SUMS.txt` 可验证冻结文件完整性。

本库未额外声明新的许可授权；外部依赖分别遵循其自身许可，Matveev 库及原论文作者的贡献已明确引用。
