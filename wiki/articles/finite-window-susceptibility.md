---
{
  "id": "finite-window-susceptibility",
  "title": "Susceptibility in the finite critical window",
  "subtitle": "Marked clusters control the expectation above the reference point",
  "kind": "theorem",
  "category": "Critical phenomena",
  "summary": "A differential inequality for the second moment of the marked volume controls susceptibility above the reference point. It completes the finite-window expectation bound and gives moments of the largest component.",
  "context": [
    "Independent bond percolation on a finite connected simple vertex-transitive graph, with degree $m$ and $N$ vertices.",
    "Marks are independent Bernoulli variables with parameter $\\gamma$.",
    "The triangle condition is imposed only at the reference parameter $p_c$."
  ],
  "related": [
    "finite-triangle-window",
    "finite-graph-criticality",
    "cluster-partitions",
    "ghost-fields"
  ],
  "sourceIds": [
    "borgs-chayes-finite-window"
  ],
  "aliases": [
    "positive-window susceptibility",
    "marked cluster second moment",
    "finite-window component moments"
  ],
  "prototypeUses": []
}
---

<p>On a finite transitive graph satisfying a small <a href="/articles/triangle-condition/">triangle condition</a> at a reference parameter with susceptibility $\lambda N^{1/3}$, susceptibility stays of order $N^{1/3}$ throughout a bounded critical window. Above the reference point, an explicit bound has order $N^{1/3}+\varepsilon^2N$, where $\varepsilon=m(p-p_c)$. Independent vertex marks provide the estimate: a differential inequality transports the second moment of the total volume of clusters containing a mark.</p>
<p>The marked-volume argument follows Borgs, Chayes, van der Hofstad, Slade and Spencer (2005) [@borgs-chayes-finite-window, Section 8 and Appendix A.3]. Combining the susceptibility bound with the <a href="/articles/cluster-partitions/">component partition</a> controls moments of the largest component and of the total squared component mass. Successive exposure of distinct clusters also gives an exponential bound for the square root of that mass.</p>

## Definitions and setting {#section-setting}

<p>Consider <a href="/articles/product-model/">independent bond percolation</a> with parameter $p$ on a finite connected simple vertex-transitive graph with $N$ vertices and degree $m$. The cluster of a root $o$ is $K_o$. The <a href="/articles/ghost-fields/">vertex marks</a> are independent of each other and of the bonds.</p>
<p>Let $S=|K_o|$, $\chi(p)=\mathbb E_pS$, and mark each vertex independently with probability $\gamma\in(0,1)$. Write $\zeta=1-\gamma$, let $G$ be the set of marked vertices, and put</p>
<div class="math-display">$$M=\mathbb P_{p,\gamma}(o\leftrightarrow G),\qquad Z=\sum_x\mathbf1_{\{x\leftrightarrow G\}},\qquad Q=\mathbb E_{p,\gamma}Z^2.$$</div>
<p>The two parts of the susceptibility are</p>
<div class="math-display">$$\chi_0=\mathbb E_p[S \zeta^S],\qquad \chi_1=\mathbb E_p[S(1-\zeta^S)],\qquad \chi=\chi_0+\chi_1.$$</div>

<p>For the reference-point results, fix $p_c\in(0,1/2]$, put $H=\chi(p_c)\ge100$, and write $\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$. Assume</p>
<div class="math-display">$$\sum_{u,v}\tau_{p_c}(x,u)\tau_{p_c}(u,v)\tau_{p_c}(v,y)\le\mathbf1_{\{x=y\}}+a\qquad(x,y\in V),\qquad a\le\frac1{100}.$$</div>
<p>The displacement is $\varepsilon=m(p-p_c)$. The general component-moment and product bounds below concern independent bonds on any finite nonempty vertex set, with arbitrary edge probabilities; they use $\chi_*=\max_v\mathbb E|K_v|$ for maximum susceptibility. Component sums count each component once, and $L_1$ denotes the largest size.</p>

## Statements {#section-statements}

<h3 id="section-marked-volume">Marked volume and susceptibility</h3>
<a id="tag-6AEH" data-assertion="proposition" data-title="Marked-volume and damped-cluster moment bounds on a finite transitive graph"></a>
<p>Let <a href="/articles/product-model/">independent bond percolation</a> with parameter $p$ be defined on a finite connected simple vertex-transitive graph with degree $m$ and $N$ vertices. Mark each vertex independently, independently of the bonds, with probability $\gamma$. Write $S=|K_o|$, $\zeta=1-\gamma$, $M=\mathbb P_{p,\gamma}(o\leftrightarrow G)$, $Z=\sum_x\mathbf1_{\{x\leftrightarrow G\}}$, $Q=\mathbb E_{p,\gamma}Z^2$, $\chi=\mathbb E_pS$, $\chi_0=\mathbb E_p[S\zeta^S]$ and $\chi_1=\mathbb E_p[S(1-\zeta^S)]$, where $G$ is the marked vertex set. For every $p\in[0,1]$ and $0<\gamma<1$,</p>
<div class="math-display">$$N\chi_1\le Q\le N^2M^2+N\chi_1,\qquad \chi_1\le\gamma\chi^3,$$</div>
<div class="math-display">$$\chi_0\le\frac \zeta\gamma M,\qquad B:=\mathbb E_p[S^2\zeta^S]\le\frac \zeta\gamma\chi_1.$$</div>

<h3 id="section-differential">Exposing an unmarked cluster</h3>
<a id="tag-F8QD" data-assertion="theorem" data-title="A differential inequality for the second moment of marked volume"></a>
<p>Let independent bond percolation with parameter $p$ be defined on a finite connected simple vertex-transitive graph with degree $m$ and $N$ vertices. Mark each vertex independently, independently of the bonds, with probability $\gamma$. Write $S=|K_o|$, $\zeta=1-\gamma$, $M=\mathbb P_{p,\gamma}(o\leftrightarrow G)$, $Z=\sum_x\mathbf1_{\{x\leftrightarrow G\}}$, $Q=\mathbb E_{p,\gamma}Z^2$, $\chi=\mathbb E_pS$, $\chi_0=\mathbb E_p[S\zeta^S]$ and $\chi_1=\mathbb E_p[S(1-\zeta^S)]$, where $G$ is the marked vertex set. Put $B=\mathbb E_p[S^2\zeta^S]$. At fixed $0<\gamma<1$, for $0\le p<1$, with the right derivative at zero,</p>
<div class="math-display">$$(1-p)\,\partial_p Q\le NmMB+2m\chi_0Q\le\frac{3m\zeta}{\gamma}MQ.$$</div>

<h3 id="section-transport">Transport from the triangle reference point</h3>
<a id="tag-RT85" data-assertion="theorem" data-title="An explicit susceptibility bound from finite marked-volume transport"></a>
<p>Consider independent bond percolation on a finite connected simple vertex-transitive graph with degree $m$ and $N$ vertices. Let $\chi(p)=\mathbb E_p|K_o|$ and $\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$. Fix $p_c\in(0,1/2]$, put $H=\chi(p_c)\ge100$, and assume $\sum_{u,v}\tau_{p_c}(x,u)\tau_{p_c}(u,v)\tau_{p_c}(v,y)\le\mathbf1_{\{x=y\}}+a$ for all $x,y$, with $a\le1/100$. For $p_c\le p\le1/2$, write $\varepsilon=m(p-p_c)$. For every $0<\gamma\le1/2$,</p>
<div class="math-display">$$\chi(p)\le\frac{\sqrt{96}}{\sqrt\gamma}+\frac{96\varepsilon}{\gamma}+\gamma(48N+H^3)\exp\!\left(\frac{6\sqrt{96}\,\varepsilon}{\sqrt\gamma}+\frac{576\varepsilon^2}{\gamma}\right).$$</div>

<h3 id="section-window">Susceptibility on both sides of the window</h3>
<a id="tag-CAZQ" data-assertion="theorem" data-title="Finite susceptibility is at most a volume-third term plus the squared positive displacement term"></a>
<p>Consider independent bond percolation on a finite connected simple vertex-transitive graph with degree $m$ and $N$ vertices. Let $\chi(p)=\mathbb E_p|K_o|$ and $\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$. Fix $p_c\in(0,1/2]$, put $H=\chi(p_c)\ge100$, and assume $\sum_{u,v}\tau_{p_c}(x,u)\tau_{p_c}(u,v)\tau_{p_c}(v,y)\le\mathbf1_{\{x=y\}}+a$ for all $x,y$, with $a\le1/100$. Suppose $H=\lambda N^{1/3}$, with $\lambda>0$. Then for $p_c\le p\le1/2$,</p>
<div class="math-display">$$\chi(p)\le C_\lambda\bigl(N^{1/3}+\varepsilon^2N\bigr),\qquad C_\lambda=1+20000(48+\lambda^3),\qquad\varepsilon=m(p-p_c).$$</div>
<p>Consequently, if $\Lambda\ge0$ and $p_-=p_c-\Lambda/(mN^{1/3})\ge0$, $p_+=p_c+\Lambda/(mN^{1/3})\le1/2$, then throughout $p\in[p_-,p_+]$,</p>
<div class="math-display">$$(\lambda^{-1}+\Lambda)^{-1}N^{1/3}\le\chi(p)\le\max\{\lambda,C_\lambda(1+\Lambda^2)\}N^{1/3}.$$</div>

<h3 id="section-component-moments">Moments of the largest component</h3>
<a id="tag-KSAO" data-assertion="corollary" data-title="Largest-component moments through order two and uniform integrability below order two"></a>
<p>Consider independent bond percolation on a finite connected simple vertex-transitive graph with degree $m$ and $N$ vertices. Let $\chi(p)=\mathbb E_p|K_o|$ and $\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$. Fix $p_c\in(0,1/2]$, put $H=\chi(p_c)\ge100$, and assume $\sum_{u,v}\tau_{p_c}(x,u)\tau_{p_c}(u,v)\tau_{p_c}(v,y)\le\mathbf1_{\{x=y\}}+a$ for all $x,y$, with $a\le1/100$. Suppose $H=\lambda N^{1/3}$ with $\lambda>0$, and let $\Lambda\ge0$ satisfy $p_-=p_c-\Lambda/(mN^{1/3})\ge0$ and $p_+=p_c+\Lambda/(mN^{1/3})\le1/2$. Let $L_1=\max_x|K_x|$. For every $0<r\le2$ there are positive finite constants $c_r,C_r$, depending only on $\lambda,\Lambda,r$, such that</p>
<div class="math-display">$$c_rN^{2r/3}\le\mathbb E_pL_1^r\le C_rN^{2r/3}\qquad(p_-\le p\le p_+).$$</div>
<p>Also $\mathbb E_p\sum_C|C|^2=N\chi(p)$ is bounded above and below by positive constant multiples of $N^{4/3}$. For any family of graphs and parameters satisfying the same hypotheses, the variables $(L_1/N^{2/3})^r$ are uniformly integrable for every fixed $0<r<2$.</p>

## Examples {#section-examples}

<p><em>The reference point.</em> Taking $\varepsilon=0$ in the <a href="#section-transport">transport estimate</a> gives $\chi(p_c)\le\sqrt{96}/\sqrt\gamma+\gamma(48N+H^3)$. With $H=\lambda N^{1/3}$, the <a href="#section-window">window theorem</a> places susceptibility on the $N^{1/3}$ scale.</p>
<p><em>A bounded positive window.</em> If $0\le\varepsilon\le\Lambda N^{-1/3}$, the positive-displacement term satisfies $\varepsilon^2N\le\Lambda^2N^{1/3}$. Thus the explicit susceptibility bound is uniform over that part of the window.</p>
<p><em>Power and exponential cluster weights.</em> The polynomial moment theorem uses the weights $|C|^r$, $r\ge2$. The <a href="#section-cluster-exponential-product">cluster-product theorem</a> applies to $f(s)=e^{t(s/a)^2}-1$, whose superadditivity is verified in its proof.</p>

## Idea of the proofs {#section-idea}

<p>Marking splits susceptibility into the contribution from unmarked clusters and that from marked clusters. The field bound controls the first; the marked-volume differential inequality controls the second by transporting it from the triangle reference point. The component partition then turns susceptibility into component-mass estimates.</p>

## Proofs {#section-proofs}

<p><em>Idea.</em> Pairs counted by $Z^2$ lie either in the same cluster or in distinct clusters. The first contribution is $N\chi_1$; exposing one cluster bounds the second by the product of marked-connection probabilities, and the <a href="/articles/tree-graph/">tree-graph bound</a> controls the remaining moment.</p>
:::details Proof of marked volume and susceptibility
<p>In a fixed bond configuration the distinct clusters form a partition. In the expansion of $Z^2$, pairs in the same marked cluster contribute $\sum_C|C|^2\mathbf1_{\{C\cap G\ne\varnothing\}}$. Its expectation is $N\chi_1$. All other terms are nonnegative, proving the lower bound.</p>
<p>For a pair in different marked clusters, expose $K_x=A$ and its marks. Conditional on this cluster and on its containing a mark, the bonds within $V\setminus A$ and the marks there retain their product law. A vertex $y\notin A$ is marked-connected in that induced graph with probability at most $M$, by coupling with the full graph. Thus $\mathbb P(x\leftrightarrow G,y\leftrightarrow G,x\not\leftrightarrow y)\le M^2$. Summing gives the upper bound for $Q$.</p>
<p>The scalar inequalities</p>
<div class="math-display">$$1-\zeta^s\le\gamma s,\qquad \gamma s \zeta^s\le \zeta(1-\zeta^s)\qquad(s\ge1)$$</div>
<p>give all three remaining bounds, except for $\mathbb ES^2\le\chi^3$. For that estimate sum the <a href="/tag/L82Q/">three-point tree inequality</a> over its two terminal vertices:</p>
<div class="math-display">$$\mathbb E_pS^2=\sum_{x,y}\mathbb P_p(o\leftrightarrow x,o\leftrightarrow y)\le\sum_{z,x,y}\tau_p(o,z)\tau_p(z,x)\tau_p(z,y)=\chi^3.$$</div>
<p>The second scalar inequality follows from $1-\zeta^s=\gamma\sum_{j=0}^{s-1}\zeta^j\ge\gamma s \zeta^{s-1}$. Apply it once as written and once after multiplying by $s$.</p>
:::

<p><em>Idea.</em> Opening a bond changes $Z$ precisely when it attaches an unmarked cluster to a marked one. Exposing the unmarked cluster leaves an independent configuration on its complement, which bounds both terms in the increment of $Z^2$.</p>
:::details Proof of exposing an unmarked cluster
<p>All expectations are polynomials. Apply the finite product derivative formula to $Z^2$, and express each summand using the configuration in which the edge is closed. Opening a closed edge changes $Z$ only when exactly one endpoint belongs to a marked cluster. Orient such an edge as $(u,v)$, with $u\leftrightarrow G$ and $v\not\leftrightarrow G$. If $s_v=|K_v|$, opening it increases $Z$ by $s_v$, and increases $Z^2$ by $s_v^2+2s_vZ$. Hence the exact identity is</p>
<div class="math-display">$$(1-p)\partial_pQ=\sum_{(u,v):\,u\sim v}\mathbb E_{p,\gamma}\!\left[\mathbf1_{\{u\leftrightarrow G,\ v\not\leftrightarrow G\}}(s_v^2+2s_vZ)\right].$$</div>
<p>A contributing unoriented edge has exactly one orientation of this kind. The edge is automatically closed when its endpoints have these different marking statuses.</p>
<p>Condition on $K_v=A$ and on $A$ having no mark. This fixes its boundary bonds closed and its internal marks absent, but leaves an independent bond-and-mark configuration on $V\setminus A$. For every increasing event there, its conditional probability is at most its probability in the full graph. In particular, for each fixed adjacent pair $(u,v)$,</p>
<div class="math-display">$$\mathbb E[\mathbf1_{\{u\leftrightarrow G,\ v\not\leftrightarrow G\}}s_v^2]\le MB,$$</div>
<p>and, for each $x$,</p>
<div class="math-display">$$\mathbb E[\mathbf1_{\{u\leftrightarrow G,\ x\leftrightarrow G,\ v\not\leftrightarrow G\}}s_v]\le\chi_0\,\mathbb P_{p,\gamma}(u\leftrightarrow G,x\leftrightarrow G).$$</div>
<p>If $u$ or $x$ lies in $A$, the relevant conditional probability is zero. Otherwise the simultaneous connections on the right are increasing events in the induced complement. Summing the first inequality over the $Nm$ oriented edges gives $NmMB$. Summing the second over $x$ and the edges gives $m\chi_0Q$, since every $u$ has $m$ neighbors. This proves the first differential bound.</p>
<p>Finally $NB\le(\zeta/\gamma)N\chi_1\le(\zeta/\gamma)Q$ and $\chi_0\le(\zeta/\gamma)M$. Substitution gives the second bound.</p>
:::

<p><em>Idea.</em> The <a href="/articles/finite-triangle-window/">finite field bound</a> controls the marked-connection probability above the reference point. Integrating the logarithmic differential inequality transports the second moment of the marked volume, and splitting susceptibility into marked and unmarked parts gives the estimate.</p>
:::details Proof of transport from the triangle reference point
<p>The <a href="/tag/1T2M/">finite inverse-field argument</a>, before converting the field to a root tail, gives</p>
<div class="math-display">$$M(p,\gamma)\le\sqrt{48h}+96\varepsilon\le\sqrt{96\gamma}+96\varepsilon,\qquad h=-\log(1-\gamma)\le2\gamma.$$</div>
<p>Thus $\chi_0\le M/\gamma$ gives the first two terms of the desired estimate. At $p_c$, the preceding moment bounds and the <a href="/tag/KQN9/">finite field bound</a> $M(p_c,\gamma)^2\le48\gamma$ give</p>
<div class="math-display">$$Q(p_c,\gamma)\le\gamma N(48N+H^3).$$</div>
<p>Since $Q>0$, integrate its logarithmic derivative. The function $M(t,\gamma)/(1-t)$ is nondecreasing in $t$, so</p>
<div class="math-display">$$Q(p,\gamma)\le Q(p_c,\gamma)\exp\!\left(\frac{3\varepsilon \zeta}{\gamma(1-p)}M(p,\gamma)\right)\le Q(p_c,\gamma)\exp\!\left(\frac{6\varepsilon}{\gamma}M(p,\gamma)\right).$$</div>
<p>Now use $\chi_1\le Q/N$, substitute the field bound, and add $\chi_0$.</p>
:::

<p><em>Idea.</em> Choose the mark probability proportional to the square of the larger of the parameter displacement and $N^{-1/3}$. The transport exponent then stays bounded; the deterministic bound $\chi\le N$ handles larger displacements, and monotonicity joins the two sides of the window.</p>
:::details Proof of susceptibility on both sides of the window
<p>Put $\eta=\max\{\varepsilon,N^{-1/3}\}$. If $\eta\le1/200$, take $\gamma=10000\eta^2\le1/4$ in the preceding estimate. Since $\sqrt{96}<10$, its exponential factor is less than $2$: the exponent is at most</p>
<div class="math-display">$$6\left(\frac{\sqrt{96}}{100}+\frac{96}{10000}\right)<\frac23<\log2.$$</div>
<p>The first two terms sum to at most $1/\eta$. Therefore</p>
<div class="math-display">$$\chi(p)\le\eta^{-1}+20000(48+\lambda^3)\eta^2N\le C_\lambda(N^{1/3}+\varepsilon^2N).$$</div>
<p>Here $\eta^{-1}\le N^{1/3}$ and $\eta^2N=\max\{\varepsilon^2N,N^{1/3}\}$. If $\eta>1/200$, the deterministic bound $\chi\le N<40000\eta^2N$ gives the same conclusion, since $C_\lambda>40000$.</p>
<p>For the lower bound in the window apply the <a href="/tag/F5Y5/">finite susceptibility lower bound</a> at $p_-$, then use monotonicity. For the upper bound use $\chi(p)\le H$ below $p_c$, and the susceptibility estimate with $\varepsilon\le\Lambda N^{-1/3}$ above it. The constants are uniform in the graph size.</p>
:::

<p><em>Idea.</em> The component partition bounds $L_1^2$ by the sum of squared component sizes. The susceptibility estimate gives its expectation, while the <a href="/articles/finite-triangle-window/">component-window lower bound</a> gives a positive probability of a component on the $N^{2/3}$ scale.</p>
:::details Proof of moments of the largest component
<p>The <a href="/tag/TUD2/">cluster partition identity</a> gives</p>
<div class="math-display">$$L_1^2\le\sum_C|C|^2=\sum_x|K_x|,\qquad \mathbb E_pL_1^2\le N\chi(p)\le K N^{4/3},$$</div>
<p>where $K=\max\{\lambda,C_\lambda(1+\Lambda^2)\}$. Concavity of $t^{r/2}$ gives the upper bound for $r\le2$. The <a href="/tag/CBIL/">component-window theorem</a> supplies a constant $D=D(\lambda,\Lambda)$. With $A=\max\{1,2D\}$ it gives $\mathbb P(L_1\ge N^{2/3}/A)\ge1/2$, hence $\mathbb EL_1^r\ge N^{2r/3}/(2A^r)$. The assertion for the sum of squared sizes follows from the same partition identity and the two-sided susceptibility bounds.</p>
<p>Finally put $X=L_1/N^{2/3}$. For $R>0$ and $r<2$,</p>
<div class="math-display">$$\mathbb E[X^r\mathbf1_{\{X>R\}}]\le R^{r-2}\mathbb EX^2\le KR^{r-2}\longrightarrow0.$$</div>
<p>This proves the stated uniform integrability.</p>
:::

## Consequences and applications {#section-consequences}

<p>The <a href="#section-window">finite-window susceptibility theorem</a> and the <a href="#section-total-squared-mass-moments">polynomial moment bound</a> give all positive moments of $N^{-4/3}\sum_C|C|^2$, and hence all positive moments of $L_1/N^{2/3}$, uniformly under its bounded-window hypotheses.</p>
<p>The <a href="#section-squared-mass-exponential">exponential estimate</a> controls the exponential of the $\ell^2$ norm of the normalized component-size vector.</p>

## Variants and generalisations {#section-variants}

<h3 id="section-total-squared-mass-moments">Moments of the total squared component mass</h3>
<a id="tag-YN7V" data-assertion="theorem" data-title="A uniform susceptibility bound controls every polynomial moment of the total squared component mass"></a>
<p>Consider <a href="/articles/product-model/">independent bond percolation</a> on a finite nonempty vertex set of size $N$. Put $\chi_*=\max_v\mathbb E|K_v|$, and let $\mathcal P_m$ denote the set of partitions of $\{1,\ldots,m\}$. For every integer $m\ge1$,</p>
<div class="math-display">$$\mathbb E\left(\sum_C|C|^2\right)^m
\le\sum_{\pi\in\mathcal P_m}
N^{|\pi|}\chi_*^{4m-3|\pi|}
\prod_{B\in\pi}(4|B|-5)!!,$$</div>
<p>where $(-1)!!=1$. Consequently, if $\chi_*\le K N^{1/3}$, then for every real $q>0$ there is a finite constant $C_{K,q}$ such that</p>
<div class="math-display">$$\mathbb E\left(N^{-4/3}\sum_C|C|^2\right)^q\le C_{K,q}.$$</div>

<p><em>Idea.</em> Expand the power of the sum by grouping positions that select the same cluster. Successive cluster exposure bounds each distinct-cluster product by a product of expectations, and the <a href="/articles/tree-graph/">tree-graph moment bound</a> supplies each factor.</p>
:::details Proof of moments of the total squared component mass
<p>For integers $r\ge2$, write $U_r=\mathbb E\sum_C|C|^r$. Counting each cluster once at each of its vertices, and applying <a href="/tag/Y84V/">the tree-graph moment bound</a>, gives</p>
<div class="math-display">$$U_r=\sum_v\mathbb E|K_v|^{r-1}
\le N(2r-5)!!\,\chi_*^{2r-3}.$$</div>
<p>We first show that, for any $r_1,\ldots,r_k\ge2$, the ordered sum over distinct clusters satisfies</p>
<div class="math-display">$$\mathbb E\sum_{C_1,\ldots,C_k\ {\rm distinct}}
\prod_{j=1}^k|C_j|^{r_j}\le\prod_{j=1}^k U_{r_j}.$$</div>
<p>Use induction, simultaneously for every induced subgraph of the original model, with the constants $U_r$ always taken in the original graph. Conditional on a specified set $A$ being a cluster of an induced graph, the bonds in its complement retain their independent laws. The induction hypothesis bounds the expected contribution of the remaining $k-1$ distinct clusters by $\prod_{j=2}^kU_{r_j}$. Sum over $A$, with weight $|A|^{r_1}\mathbb P(A\text{ is a cluster})$. The resulting first factor is at most $U_{r_1}$: under the natural coupling, adding vertices and bonds can only increase $\sum_C|C|^{r_1}$. This also proves the induction base. The complement is allowed to be empty, in which case a nonempty cluster sum is zero.</p>
<p>Expand the $m$th power of $\sum_C|C|^2$, and group its ordered $m$-tuples according to which positions select the same cluster. A partition $\pi$ contributes an ordered distinct-cluster sum with exponents $2|B|$, with the blocks ordered by their least elements. Its expectation is at most $\prod_{B\in\pi}U_{2|B|}$. Substituting the preceding bound proves the formula.</p>
<p>If $\chi_*\le K N^{1/3}$, each term has volume exponent $|\pi|+(4m-3|\pi|)/3=4m/3$. This proves the normalized bound for integer $m$. For real $q>0$, choose an integer $m\ge q$ and apply $\mathbb EZ^q\le(\mathbb EZ^m)^{q/m}$. </p>
:::

<h3 id="section-squared-mass-exponential">Exponential control of the square-root mass</h3>
<a id="tag-81TZ" data-assertion="theorem" data-title="Uniform susceptibility gives an explicit exponential moment for the square root of total squared component mass"></a>
<p>For independent bond percolation on a finite nonempty vertex set of size $N$, with arbitrary edge probabilities, put</p>
<div class="math-display">$$
T=\sum_C|C|^2,\qquad
\chi_*=\max_v\mathbb E|K_v|,\qquad \mathcal H=\max\{N\chi_*,\chi_*^4\}.
$$</div>
<p>For every integer $m\ge1$ and every $0\le\theta<1/\sqrt8$,</p>
<div class="math-display">$$
\mathbb ET^m\le(8\mathcal H)^m(2m)!,
\qquad
\mathbb E\exp\!\left(\theta\sqrt{T/\mathcal H}\right)
\le\frac{2}{1-8\theta^2}.
$$</div>
<p>In particular, for $u\ge0$,</p>
<div class="math-display">$$
\mathbb P(T\ge \mathcal Hu^2)\le\min\{1,4e^{-u/4}\}.
$$</div>
<p>If $\chi_*\le K N^{1/3}$, set $\kappa=\max\{K,K^4\}$. Then</p>
<div class="math-display">$$
\mathbb E\exp\!\left(\theta N^{-2/3}\sqrt T\right)
\le\frac{2}{1-8\kappa\theta^2}
\qquad\left(0\le\theta<(8\kappa)^{-1/2}\right).
$$</div>

<p><em>Idea.</em> Keep the factorial dependence on moment order in the polynomial bound. A recursion for set partitions bounds its coefficients, and the even-power series for the hyperbolic cosine gives the exponential estimate.</p>
:::details Proof of exponential control of the square-root mass
<p>For a partition with $k$ blocks, the scale in the <a href="/tag/YN7V/">polynomial moment bound</a> is
$N^k\chi_*^{4m-3k}=(N\chi_*)^k(\chi_*^4)^{m-k}\le \mathcal H^m$. Also, for $s\ge1$,</p>
<div class="math-display">$$
(4s-5)!!\le(4s-1)!!
=\frac{(4s)!}{2^{2s}(2s)!}
\le4^s(2s)!.
$$</div>
<p>The last inequality is $\binom{4s}{2s}\le2^{4s}$. Let
$B_m=\sum_{\pi\in\mathcal P_m}\prod_{B\in\pi}(2|B|)!$, with $B_0=1$.
Choosing the block containing the first element gives</p>
<div class="math-display">$$
B_m=\sum_{s=1}^m\binom{m-1}{s-1}(2s)!\,B_{m-s}.
$$</div>
<p>We claim $B_m\le2^m(2m)!$. Inductively, division by $2^m(2m)!$ bounds the last sum by</p>
<div class="math-display">$$
\sum_{s=1}^m2^{-s}
\frac{\binom{m-1}{s-1}}{\binom{2m}{2s}}
\le\sum_{s=1}^m2^{-s}<1.
$$</div>
<p>For the binomial comparison, an $s$-element subset of an $m$-element set embeds among the $2s$-element subsets of two disjoint copies by taking both copies of each chosen element; moreover $\binom{m-1}{s-1}\le\binom ms$. The induction begins at $m=0$. Applying the two coefficient bounds to the <a href="/tag/YN7V/">polynomial moment bound</a> proves $\mathbb ET^m\le(8\mathcal H)^m(2m)!$.</p>
<p>Set $R=\sqrt{T/\mathcal H}$. Since $e^{\theta R}\le2\cosh(\theta R)$, the nonnegative series and the even-moment bound give</p>
<div class="math-display">$$
\mathbb E e^{\theta R}
\le2\sum_{m\ge0}\frac{\theta^{2m}\mathbb ER^{2m}}{(2m)!}
\le2\sum_{m\ge0}(8\theta^2)^m.
$$</div>
<p>This proves the exponential estimate. Markov's inequality at $\theta=1/4$ gives the tail bound. Finally $\mathcal H\le\kappa N^{4/3}$, so monotonicity gives the normalized estimate. </p>
:::

<h3 id="section-cluster-exponential-product">Products over distinct clusters</h3>
<a id="tag-1NYQ" data-assertion="proposition" data-title="Superadditive cluster weights bound multiplicative cluster functionals by the exponential of their first cluster sum"></a>
<p>Consider independent bonds on a finite nonempty set of $N$ vertices. Let $f:\{0,\ldots,N\}\to[0,\infty)$ satisfy $f(0)=0$ and
$f(u+v)\ge f(u)+f(v)$ whenever $u+v\le N$. Put $U_f=\mathbb E\sum_C f(|C|)$. Then</p>
<div class="math-display">$$
\mathbb E\prod_C\bigl(1+f(|C|)\bigr)
\le \sum_{k=0}^N\frac{U_f^k}{k!}\le e^{U_f}.
$$</div>
<p>In particular, for $a>0$, $t\ge0$, and</p>
<div class="math-display">$$
S_a=a^{-2}\sum_C|C|^2,\qquad R_a=a^{-1}\max_C|C|,
$$</div>
<p>one has</p>
<div class="math-display">$$
\mathbb E e^{tS_a}
\le \exp\!\left\{\mathbb E\sum_C
                  \bigl(e^{t|C|^2/a^2}-1\bigr)\right\}
\le \exp\!\left\{t(\mathbb ES_a^2)^{1/2}
                     (\mathbb E e^{2tR_a^2})^{1/2}\right\}.
$$</div>

<p><em>Idea.</em> Superadditivity makes the sum of cluster weights increase when vertices or bonds are added. Successive cluster exposure therefore bounds ordered products by powers of the first cluster sum; expanding the finite product and applying Cauchy–Schwarz gives the stated comparisons.</p>
:::details Proof of products over distinct clusters
<p>Adding a vertex or an edge cannot decrease $\sum_C f(|C|)$: a new singleton contributes a nonnegative term, and a merger increases the sum by superadditivity. Thus every induced subgraph has expected cluster sum at most $U_f$, using the natural coupling with the original graph.</p>
<p>For every induced subgraph $H$ and integer $k\ge0$, we claim</p>
<div class="math-display">$$
\mathbb E_H\!\sum_{C_1,\ldots,C_k\ {\rm distinct}}
                 \prod_{j=1}^k f(|C_j|)\le U_f^k.
$$</div>
<p>The sum is over ordered clusters, and for $k=0$ it is one, even in the empty graph. Proceed by induction on $k$, simultaneously for all $H$. Conditional on a nonempty set $A$ being a cluster of $H$, the edges with both endpoints in $H\setminus A$ retain their independent laws: the conditioning concerns only edges within $A$ and its boundary. The expected remaining ordered product is at most $U_f^{k-1}$ by induction. Sum over $A$ with weight $f(|A|)$ times its cluster probability. The first factor is the expected cluster sum in $H$, at most $U_f$. This proves the claim, including zero-probability cluster events by summing only events of positive probability.</p>
<p>Expand the finite product $\prod_C(1+f(|C|))$. Its terms choosing $k$ clusters form $1/k!$ times the ordered sum just bounded. This gives the first display.</p>
<p>Take $f(s)=e^{t(s/a)^2}-1$. It is nonnegative and superadditive, since $(u+v)^2\ge u^2+v^2$ and $e^{x+y}-1\ge(e^x-1)+(e^y-1)$ for $x,y\ge0$. Also $e^x-1\le xe^x$, so</p>
<div class="math-display">$$
\sum_C\bigl(e^{t|C|^2/a^2}-1\bigr)
\le t S_a e^{tR_a^2}.
$$</div>
<p>Cauchy–Schwarz proves the last bound. All random variables here are bounded on the finite graph. </p>
:::

## History and attribution {#section-history}

<p>Borgs, Chayes, van der Hofstad, Slade and Spencer (2005) develop the finite-graph scaling window under a triangle condition [@borgs-chayes-finite-window]. The marked-volume strategy follows Section 8 and Appendix A.3 of their paper, with the decoupling here proved by exposing a cluster. The component-moment and cluster-product bounds are obtained by the partition and exposure arguments given above.</p>

## References {#section-references}

<p>C. Borgs, J. T. Chayes, R. van der Hofstad, G. Slade and J. Spencer, <em>Random subgraphs of finite graphs: I. The scaling window under the triangle condition</em>, Random Structures &amp; Algorithms 27 (2005), 137–184 [@borgs-chayes-finite-window].</p>
