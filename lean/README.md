# Qin–Lv–Li 三次 Halin 图猜想 3.1

主定理 `Halin.qin_lv_li_conjecture_3_1` 断言，三次 Halin 图有 \((1,2^5)\) 打包边染色当且仅当它不同构于三棱柱。颜色 0 的同色异边在线图中的距离至少为 2，另外五种颜色各要求距离至少为 3。三棱柱以普通六点简单图给出。 [Qin、Lv、Li，Discrete Applied Mathematics 390 (2026), 180–185](https://www.sciencedirect.com/science/article/pii/S0166218X26002507)

## 图的表示

在非叶点给有限三次平面树定根，根上三个子枝按循环次序排列。每个非根内点有两个有序子枝，从回到父点的棱之后开始读平面顺序。这个定根方式得到 `PlaneTree` 的三个有序满二叉树枝。按从左到右的顺序列出全部叶点，加入相邻叶点间的边和最后一叶回到第一叶的边。输入图可以用任意顶点类型，通过同构给出这种组合平面树表示。

- `TreeCycle.lean` 验证接口构造得到的简单图恰等于特征树与叶环的并。叶环独立地由叶序中的相邻点对定义。
- `TreeProperties.lean` 验证特征树是 Mathlib 的 `SimpleGraph.IsTree`，并证明顶点数与叶数的关系。
- `Reroot.lean` 验证移动树根时，接口映射保留所有接线。沿有序树枝归纳，可把树根移到有两个叶子的三角端。
- `Open.lean` 和 `Closed.lean` 把经过检查的有限转移转成完整接口染色。`GraphColor.lean` 通过每个接口至多接一条边，将染色转成 Mathlib 普通简单图边集上的染色。
- `Packing.lean` 证明端点约束与线图距离条件等价。`Prism.lean`、`PrismTree.lean` 和 `Shape.lean` 验证六点例外和四叶情形的全部可能定根。

## 有限证书和复算

`Banks/Profiles.lean` 保存 20 个边界谱，共 1,894 个代表状态。证书从研究目录的边界谱和转移选择出发，保留封口状态及所选证据递归依赖的状态。每个有序谱对指定一个候选输出谱。`Banks/Row*.lean` 对其中每个输出状态保存左右状态索引、颜色置换和新父口颜色，共 22,962 个见证，覆盖 400 个有序谱对。19 个需要封口的谱各有一个显式三角帽。Lean 还检查每个输出谱的叶数类别及单叶初值。

`Certificate.lean` 解析每个数字见证，核验索引范围、两次保留颜色 0 的置换、三条拼接约束及输出状态。`Closure.lean` 对任意有序满二叉树枝作归纳。复算直接读取 Lean 源代码中的证书，不依赖原搜索程序的运行结果。


## 构建与审计

在本目录使用 Lean 4.33.1 和锁定的 Mathlib 依赖。

~~~sh
lake exe cache get
lake build Halin
lake env lean Halin/Audit.lean
~~~
