# Complete Resolution of Problem 10.11 (`prob:C1-udsp`), Peralta & Saavedra (`arXiv:2612.39683v1`)

**Theorem (Complete Solution of Problem 10.11 — Complex and Real Cases).** Let $H$ be any non-zero Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (finite-dimensional, separable infinite-dimensional, or non-separable).

1. **Existence and sharp dimension-independent bound:** $C\_1(H)$ has the uniform double sphere property (UDSP). Specifically, for every extreme point $e \in \mathrm{ext}(B\_{C\_1(H)})$, every $a \in B\_{C\_1(H)}$, and every $0 < \varepsilon \le 2$ with $\Vert a - e\Vert\_1 \ge \varepsilon$, there exists $v \in \mathrm{Sph}^2\_{C\_1(H)}(e)$ satisfying the sharper finite-norm inequality

```math
\|a - v\|_1^2 + \|a - e\|_1^2 \le 2\bigl(1 + \|a\|_1^2\bigr) \le 4,
```

and in particular

```math
\|a - v\|_1 \le \sqrt{4 - \varepsilon^2} = 2 - \delta(\varepsilon), \qquad \delta(\varepsilon) := 2 - \sqrt{4 - \varepsilon^2}.
```

2. **Optimality and complete answer to the Proposition `prop:ell1-udsp` modulus question:**
   - **Complex case ($\mathbb{K} = \mathbb{C}$, any $\dim\_{\mathbb{C}} H \ge 1$):** The exact optimal UDSP modulus of $C\_1(H)$ is $\delta(\varepsilon) = 2 - \sqrt{4 - \varepsilon^2}$. Thus the complex $\ell\_1$-modulus of Proposition `prop:ell1-udsp` **CAN** be used independently of $\dim H$.
   - **Real case ($\mathbb{K} = \mathbb{R}$):** If $\dim\_{\mathbb{R}} H = 1$, then $C\_1(\mathbb{R}) \cong \mathbb{R}$ has exact modulus $\delta(\varepsilon) = \varepsilon$. However, for **every** real Hilbert space with $\dim\_{\mathbb{R}} H \ge 2$ and every $0 < \varepsilon < 2$, the real $\ell\_1$-modulus $\delta(\varepsilon) = \varepsilon$ of Proposition `prop:ell1-udsp` **FAILS** on $C\_1(H)$, and the exact optimal UDSP modulus of $C\_1(H)$ is $\delta(\varepsilon) = 2 - \sqrt{4 - \varepsilon^2}$.

---

## 1. The Key Trace-Norm Inequality $(\star\star)$

Let $e\_1 \in H$ be a unit vector, $E := e\_1 e\_1^\ast$, and decompose $H = \mathbb{K} e\_1 \oplus e\_1^\perp$. Write any trace-class operator $B \in C\_1(H)$ in block form

```math
B = \begin{pmatrix} \beta & r \\ c & D \end{pmatrix}, \qquad \beta = e_1^* B e_1, \quad D = (I - E) B (I - E)|_{e_1^\perp}.
```

Equip the exterior square $\Lambda^2 H$, identified with the antisymmetric subspace of $H \otimes\_2 H$ via $x \wedge y := \frac{1}{\sqrt{2}}(x \otimes y - y \otimes x)$, with the induced Hilbert inner product, so that $\{e\_i \wedge e\_j : i < j\}$ is an orthonormal basis of $\Lambda^2 H$ for any orthonormal basis $\{e\_i\}$ of $H$, and $w \mapsto e\_1 \wedge w$ is a linear isometry from $e\_1^\perp$ onto $e\_1 \wedge e\_1^\perp$.

**Lemma 1 $(\star\star)$.** For every trace-class operator $B \in C\_1(H)$ (real or complex, finite- or infinite-dimensional),

```math
\|B - E\|_1^2 \le \|B\|_1^2 + 1 - 2\mathrm{Re}\,\beta + 2\|D\|_1. \qquad (\star\star)
```

*Proof.* For any $Y \in C\_1(H)$ with singular values $s\_1 \ge s\_2 \ge \cdots \ge 0$, the exterior square $\Lambda^2 Y \in C\_1(\Lambda^2 H)$, defined by $(\Lambda^2 Y)(x \wedge y) = (Yx) \wedge (Yy)$, has singular values $\{s\_i s\_j : i < j\}$, so

```math
\|Y\|_1^2 = \left(\sum_i s_i\right)^2 = \sum_i s_i^2 + 2\sum_{i < j} s_i s_j = \|Y\|_2^2 + 2\|\Lambda^2 Y\|_1. \qquad (1)
```

Furthermore, in the Hilbert–Schmidt norm,

```math
\|B - E\|_2^2 = \|B\|_2^2 + 1 - 2\mathrm{Re}\,\beta. \qquad (2)
```

Decompose $\Lambda^2 H = (e\_1 \wedge e\_1^\perp) \oplus \Lambda^2(e\_1^\perp)$ orthogonally. For every $w \in e\_1^\perp$, using $E e\_1 = e\_1$, $E w = 0$, and $B w = (r w) e\_1 + D w$ (so $e\_1 \wedge B w = e\_1 \wedge D w$),

```math
(\Lambda^2 B - \Lambda^2(B - E))(e_1 \wedge w) = (B e_1) \wedge (B w) - (B e_1 - e_1) \wedge (B w) = e_1 \wedge (B w) = e_1 \wedge (D w),
```

while for all $w\_1, w\_2 \in e\_1^\perp$, $(\Lambda^2(B - E))(w\_1 \wedge w\_2) = (B w\_1) \wedge (B w\_2) = (\Lambda^2 B)(w\_1 \wedge w\_2)$. Thus

```math
\Lambda^2(B - E) = \Lambda^2 B - S, \qquad S|_{e_1 \wedge e_1^\perp} = e_1 \wedge D, \qquad S|_{\Lambda^2(e_1^\perp)} = 0.
```

Since $w \mapsto e\_1 \wedge w$ is an isometry from $e\_1^\perp$ onto $e\_1 \wedge e\_1^\perp$, $S$ is unitarily equivalent to $D \oplus 0$, whence $\Vert S\Vert\_1 = \Vert D\Vert\_1$. By the triangle inequality on $C\_1(\Lambda^2 H)$,

```math
\|\Lambda^2(B - E)\|_1 \le \|\Lambda^2 B\|_1 + \|D\|_1.
```

Combining this with (1) and (2) yields $(\star\star)$. $\square$

---

## 2. Proof of Part 1 (All Real or Complex Hilbert Spaces $H$)

**Reduction to $E = e\_1 e\_1^\ast$.** Let $e \in \mathrm{ext}(B\_{C\_1(H)})$. Both over $\mathbb{C}$ and $\mathbb{R}$, every extreme point of $B\_{C\_1(H)}$ is a rank-one partial isometry $e = \eta \xi^\ast$ with $\Vert\eta\Vert = \Vert\xi\Vert = 1$. Choosing unitaries (orthogonal operators over $\mathbb{R}$) $W\_1, W\_2$ on $H$ with $W\_1 \eta = e\_1$ and $W\_2 \xi = e\_1$, the surjective linear isometry $x \mapsto W\_1 x W\_2^\ast$ of $C\_1(H)$ maps $e$ to $E := e\_1 e\_1^\ast$. Thus we may assume $e = E$.

If $a = 0$, then $\Vert a - E\Vert\_1 = 1$ (so $0 < \varepsilon \le 1$) and taking $v = -E \in \mathrm{Sph}^2\_{C\_1(H)}(E)$ gives $\Vert a - v\Vert\_1^2 + \Vert a - E\Vert\_1^2 = 1 + 1 = 2(1 + \Vert a\Vert\_1^2) \le 4$.

Assume henceforth $a \neq 0$ with $\rho := \Vert a\Vert\_1 \in (0, 1]$, and put $\varepsilon\_0 := \Vert a - E\Vert\_1$ and $M := (I - E) a (I - E)|\_{e\_1^\perp} \in C\_1(e\_1^\perp)$. Since the adjoint map $x \mapsto x^\ast$ is a surjective (conjugate-linear over $\mathbb{C}$, linear over $\mathbb{R}$) isometry of $C\_1(H)$ fixing $E$ — hence preserving $\mathrm{Sph}^2\_{C\_1(H)}(E)$, $\Vert a\Vert\_1$, $\Vert a - E\Vert\_1$, and $\Vert a - v\Vert\_1$ — and sending $M \mapsto M^\ast$, we may assume without loss of generality that

```math
\dim \ker(M) \le \dim \ker(M^*).
```

Let $a = \rho V P$ be the polar decomposition of $a$, where $P := \rho^{-1}|a| \ge 0$, $\mathrm{tr}(P) = 1$, and $V$ is a partial isometry satisfying $V^\ast V P = P$. (We do **not** extend $V$ to a unitary.)

Let $M = T |M|$ be the polar decomposition of $M$ on $e\_1^\perp$, where $T$ is a partial isometry from $(\ker M)^\perp = \overline{\mathrm{ran}}(|M|)$ onto $(\ker M^\ast)^\perp = \overline{\mathrm{ran}}(M)$. Since $\dim \ker(M) \le \dim \ker(M^\ast)$, pick a linear isometry $T\_0 : \ker(M) \to \ker(M^\ast)$ and set $\widetilde T := T \oplus T\_0$ on $e\_1^\perp = (\ker M)^\perp \oplus \ker(M)$. Then $\widetilde T$ is an **isometry** on $e\_1^\perp$ ($\widetilde T^\ast \widetilde T = I\_{e\_1^\perp}$) satisfying $\widetilde T^\ast M = |M|$. Define

```math
W_\infty := E \oplus (-\widetilde T), \qquad v_\infty := -W_\infty P.
```

Then $W\_\infty$ is an isometry on $H$ ($W\_\infty^\ast W\_\infty = I\_H$) with $W\_\infty e\_1 = e\_1$ and $W\_\infty^\ast e\_1 = e\_1$. Hence $\Vert v\_\infty\Vert\_1 = \Vert W\_\infty P\Vert\_1 = \Vert P\Vert\_1 = 1$, and

```math
2 \ge \|E - v_\infty\|_1 = \|E + W_\infty P\|_1 \ge \mathrm{Re}\,\mathrm{tr}\bigl(W_\infty^*(E + W_\infty P)\bigr) = \mathrm{tr}(E) + \mathrm{tr}(P) = 2,
```

showing that $v\_\infty \in \mathrm{Sph}^2\_{C\_1(H)}(E)$.

**General unitary bound $(\dagger)$.** Let $U = E \oplus U\_2$ be *any* unitary (orthogonal over $\mathbb{R}$) operator on $H = \mathbb{K} e\_1 \oplus e\_1^\perp$, and put $v\_U := -U^\ast P \in \mathrm{Sph}^2\_{C\_1(H)}(E)$.

1. Since $a - v\_U = (\rho V + U^\ast) P$, $V^\ast V P = P$, $U U^\ast P = P$, and $V P = \rho^{-1} a$, the Cauchy–Schwarz inequality for trace-class/Hilbert–Schmidt operators yields

```math
\|a - v_U\|_1^2 = \bigl\|(\rho V + U^*) P^{1/2} \cdot P^{1/2}\bigr\|_1^2 \le \bigl\|(\rho V + U^*) P^{1/2}\bigr\|_2^2 \|P^{1/2}\|_2^2
```

```math
= \mathrm{tr}\bigl(P(\rho V^* + U)(\rho V + U^*)\bigr) = \rho^2 + 1 + 2\mathrm{Re}\,\mathrm{tr}(U a).
```

2. Applying Lemma 1 $(\star\star)$ to $B := U a$ — where $\Vert B\Vert\_1 = \rho$, $\Vert B - E\Vert\_1 = \Vert U(a - E)\Vert\_1 = \varepsilon\_0$ (as $U E = E$), $\beta = e\_1^\ast U a e\_1$, and $D\_B = U\_2 M$ — gives

```math
\varepsilon_0^2 \le \rho^2 + 1 - 2\mathrm{Re}(e_1^* U a e_1) + 2\|U_2 M\|_1.
```

Since $\mathrm{tr}(U a) = e\_1^\ast U a e\_1 + \mathrm{tr}(U\_2 M)$, adding the two inequalities gives

```math
\|a - v_U\|_1^2 + \varepsilon_0^2 \le 2(\rho^2 + 1) + 2\bigl(\|U_2 M\|_1 + \mathrm{Re}\,\mathrm{tr}(U_2 M)\bigr). \qquad (\dagger)
```

Now put $K := (\mathrm{ran}\,\widetilde T)^\perp \subseteq \ker(M^\ast)$ and consider two cases:

- **Case 1 ($K = \{0\}$).** Then $\widetilde T$ is surjective, hence unitary on $e\_1^\perp$, so $U := W\_\infty^\ast = E \oplus (-\widetilde T^\ast)$ is unitary on $H$, $v\_U = v\_\infty$, and $U\_2 M = -\widetilde T^\ast M = -|M| \le 0$. Therefore $\Vert U\_2 M\Vert\_1 + \mathrm{Re}\,\mathrm{tr}(U\_2 M) = \mathrm{tr}(|M|) - \mathrm{tr}(|M|) = 0$, and $(\dagger)$ gives

```math
\|a - v_\infty\|_1^2 + \varepsilon_0^2 \le 2(\rho^2 + 1) \le 4.
```

- **Case 2 ($K \neq \{0\}$).** Since $M$ is compact, $\dim(\ker M)^\perp = \dim(\ker M^\ast)^\perp = \mathrm{rank}(M) \le \aleph\_0$. Because $\dim\ker(M) < \dim\ker(M^\ast)$, we necessarily have $\dim e\_1^\perp = \aleph\_0$ (if $\dim e\_1^\perp < \infty$ or $> \aleph\_0$, the two kernels have equal Hilbert dimension), $\mathrm{rank}(M) = \infty$ (if finite, both kernels have dimension $\aleph\_0$), $\dim\ker(M) < \infty$, and $1 \le \dim K \le \aleph\_0$.

  Write the singular value decomposition $M = \sum\_{n=1}^\infty s\_n h\_n g\_n^\ast$ ($s\_1 \ge s\_2 \ge \cdots > 0$, $\sum\_{n=1}^\infty s\_n < \infty$), let $B\_0$ be a finite orthonormal basis of $\ker(M)$, and let $\{f\_j : j \in J\}$ ($1 \le |J| \le \aleph\_0$) be an orthonormal basis of $K$. For each integer $N \ge 1$, both sets $R\_N := \{h\_{N+1}, h\_{N+2}, \dots\} \cup \{f\_j : j \in J\}$ and $D\_N := \{g\_{N+1}, g\_{N+2}, \dots\}$ are countably infinite; pick any bijection $\pi\_N : R\_N \to D\_N$ and define a **unitary** operator $U\_2^{(N)}$ on $e\_1^\perp$ by

```math
U_2^{(N)} h_n = -g_n\ (1 \le n \le N), \qquad U_2^{(N)}(T_0 b) = -b\ (b \in B_0), \qquad U_2^{(N)} x = -\pi_N(x)\ (x \in R_N).
```

  Set $U^{(N)} := E \oplus U\_2^{(N)}$ and $v^{(N)} := -(U^{(N)})^\ast P$.

  - On the orthonormal basis $\{e\_1\} \cup B\_0 \cup \{g\_n : n \ge 1\}$ of $H$, we have $(U^{(N)})^\ast x = W\_\infty x$ for every $N$ large enough; since $\Vert(U^{(N)})^\ast\Vert = 1$, it follows that $(U^{(N)})^\ast \to W\_\infty$ strongly on $H$. Expanding $P = \sum\_k p\_k \phi\_k \phi\_k^\ast$ ($p\_k > 0$, $\sum\_k p\_k = 1$, $\Vert\phi\_k\Vert = 1$), we obtain

```math
\|v^{(N)} - v_\infty\|_1 \le \sum_k p_k \bigl\|(U^{(N)})^* \phi_k - W_\infty \phi_k\bigr\| \xrightarrow{N \to \infty} 0
```

by the Dominated Convergence Theorem (each term is bounded by $2 p\_k$). Hence $\Vert a - v^{(N)}\Vert\_1 \to \Vert a - v\_\infty\Vert\_1$.

  - Furthermore, $\Vert U\_2^{(N)} M\Vert\_1 = \sum\_{n=1}^\infty s\_n$ and $\mathrm{tr}(U\_2^{(N)} M) = -\sum\_{n=1}^N s\_n + \sum\_{n > N} s\_n \langle U\_2^{(N)} h\_n, g\_n \rangle$, so

```math
\|U_2^{(N)} M\|_1 + \mathrm{Re}\,\mathrm{tr}(U_2^{(N)} M) = \sum_{n > N} s_n \bigl(1 + \mathrm{Re}\langle U_2^{(N)} h_n, g_n \rangle\bigr) \le 2\sum_{n > N} s_n.
```

  - Applying $(\dagger)$ to $U^{(N)}$ and letting $N \to \infty$ gives

```math
\|a - v_\infty\|_1^2 + \varepsilon_0^2 \le 2(\rho^2 + 1) \le 4.
```

This proves Part 1 for every non-zero real or complex Hilbert space $H$. $\square$

---

## 3. Proof of Part 2 (Sharp Optimality and Failure of the Real $\ell\_1$-Modulus)

**Proposition.** Let $H$ be any real or complex Hilbert space with $\dim\_{\mathbb{R}} H \ge 2$, and let $0 < \varepsilon \le 2$. Then there exist $E \in \mathrm{ext}(B\_{C\_1(H)})$ and $a \in S\_{C\_1(H)}$ with $\Vert a - E\Vert\_1 = \varepsilon$ such that

```math
\|a - v\|_1 \ge \sqrt{4 - \varepsilon^2} \qquad \text{for every } v \in \mathrm{Sph}^2_{C_1(H)}(E).
```

Consequently, for every real Hilbert space $H$ with $\dim\_{\mathbb{R}} H \ge 2$ and every $0 < \varepsilon < 2$, the real $\ell\_1$-modulus $\delta(\varepsilon) = \varepsilon$ of Proposition `prop:ell1-udsp` fails on $C\_1(H)$ (since $\sqrt{4 - \varepsilon^2} > 2 - \varepsilon$), and the exact optimal UDSP modulus of $C\_1(H)$ is $2 - \sqrt{4 - \varepsilon^2}$.

*Proof.* If $H = \mathbb{C}$, then $C\_1(\mathbb{C}) \cong \mathbb{C}$, $\mathrm{Sph}^2(1) = \{-1\}$, and $a = e^{i\theta}$ ($\sin(\theta/2) = \varepsilon/2$) gives $|a - 1| = \varepsilon$ and $|a + 1| = \sqrt{4 - \varepsilon^2}$.

Assume $\dim\_{\mathbb{K}} H \ge 2$. Pick orthonormal vectors $e\_1, e\_2 \in H$, let $\theta \in (0, \pi]$ satisfy $\sin(\theta/2) = \varepsilon/2$, and set $u := \cos\theta\, e\_1 + \sin\theta\, e\_2$, $E := e\_1 e\_1^\ast$, and $a := u e\_1^\ast \in S\_{C\_1(H)}$. Then $\Vert a - E\Vert\_1 = \Vert(u - e\_1)e\_1^\ast\Vert\_1 = \Vert u - e\_1\Vert = 2\sin(\theta/2) = \varepsilon$.

Let $v \in \mathrm{Sph}^2\_{C\_1(H)}(E)$. Since $\Vert E - v\Vert\_1 = 2 = \Vert E\Vert\_1 + \Vert-v\Vert\_1$ and $C\_1(H)^\ast = B(H)$, Hahn–Banach supplies a contraction $Z \in B(H)$ ($\Vert Z\Vert \le 1$) with $\mathrm{Re}\,\mathrm{tr}(Z(E - v)) = 2$. Because $|\mathrm{tr}(Z E)| \le 1$ and $|\mathrm{tr}(Z(-v))| \le 1$, we must have $\langle Z e\_1, e\_1 \rangle = 1$ (hence $Z e\_1 = e\_1$, $Z^\ast e\_1 = e\_1$, and $Z(e\_1^\perp) \subseteq e\_1^\perp$) and $\mathrm{tr}(Z(-v)) = 1 = \Vert v\Vert\_1 = \mathrm{tr}(P)$, where $P := |v| \ge 0$ ($\mathrm{tr}\, P = 1$). Writing the polar decomposition $-v = S P$, the identity $\mathrm{tr}((I - Z S) P) = 0$ with $\Vert Z S\Vert \le 1$ forces $Z S = I$ on $\overline{\mathrm{ran}}(P)$, hence $Z^\ast = S$ on $\overline{\mathrm{ran}}(P)$, so $-v = Z^\ast P$.

Define $Q \in B(H)$ by

```math
Q := \cos(\theta/2)\, Z + \sin(\theta/2)\,\bigl(e_1 e_2^* - (Z e_2) e_1^*\bigr).
```

For any $x = \alpha e\_1 + \beta e\_2 + y$ with $y \perp e\_1, e\_2$, using $Z e\_1 = e\_1$ and $Z(e\_1^\perp) \subseteq e\_1^\perp$,

```math
Q x = \bigl(\alpha\cos(\theta/2) + \beta\sin(\theta/2)\bigr) e_1 + Z\Bigl(\bigl(\beta\cos(\theta/2) - \alpha\sin(\theta/2)\bigr) e_2 + \cos(\theta/2)\, y\Bigr).
```

Since the two summands are orthogonal and $\Vert Z\Vert \le 1$,

```math
\|Q x\|^2 \le |\alpha\cos(\theta/2) + \beta\sin(\theta/2)|^2 + |\beta\cos(\theta/2) - \alpha\sin(\theta/2)|^2 + \cos^2(\theta/2)\|y\|^2 = |\alpha|^2 + |\beta|^2 + \cos^2(\theta/2)\|y\|^2 \le \|x\|^2,
```

so $\Vert Q\Vert \le 1$. Evaluating $\mathrm{Re}\,\mathrm{tr}(Q(a - v))$:

- $\mathrm{tr}(Q a) = \langle Q u, e\_1 \rangle = \cos\theta\cos(\theta/2) + \sin\theta\sin(\theta/2) = \cos(\theta/2)$.
- $\mathrm{tr}(Q(-v)) = \cos(\theta/2)\mathrm{tr}(Z(-v)) + \sin(\theta/2)\bigl(\langle (-v) e\_1, e\_2 \rangle - \langle (-v) Z e\_2, e\_1 \rangle\bigr)$.

  Using $-v = Z^\ast P$ and $Z e\_1 = e\_1$,

```math
\langle (-v) e_1, e_2 \rangle = \langle P e_1, Z e_2 \rangle, \qquad \langle (-v) Z e_2, e_1 \rangle = \langle P Z e_2, Z e_1 \rangle = \langle P Z e_2, e_1 \rangle = \overline{\langle P e_1, Z e_2 \rangle},
```

  so $\mathrm{Re}\bigl(\langle (-v) e\_1, e\_2 \rangle - \langle (-v) Z e\_2, e\_1 \rangle\bigr) = 0$.

Therefore $\Vert a - v\Vert\_1 \ge \mathrm{Re}\,\mathrm{tr}(Q(a - v)) = 2\cos(\theta/2) = \sqrt{4 - \varepsilon^2}$. Finally, for $H = \mathbb{R}$, $C\_1(\mathbb{R}) \cong \mathbb{R}$ is 1-dimensional real $\ell\_1$, whose exact UDSP modulus is $\delta(\varepsilon) = \varepsilon$. $\square$
