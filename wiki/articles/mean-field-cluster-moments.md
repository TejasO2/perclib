---
{
  "id": "mean-field-cluster-moments",
  "title": "Mean-field cluster moments and the volume cutoff",
  "subtitle": "Gap exponents, fractional moments and the density of large finite clusters",
  "kind": "theorem",
  "category": "Critical phenomena",
  "summary": "A cubic second moment fixes every higher moment and the susceptibility-squared volume scale. In sufficiently high dimensions this yields the gap exponent, a critical-window tail bound, and the logarithmic borderline at moment order one half.",
  "context": [
    "The lattice application is nearest-neighbour independent bond percolation on $\\mathbb Z^d$, with vertex cluster size $T_p=|K_0|$ and $q=2d$.",
    "All parameter limits are subcritical. Constants are uniform for $d\\ge d_0$ and $p_c/2\\le p<p_c$, unless dependence on a fixed moment order or cutoff is indicated.",
    "The notation $\\asymp$ denotes two-sided bounds by positive constants."
  ],
  "related": [
    "cutoff-scaling",
    "stopped-exploration",
    "multipoint-trees",
    "green-free-triangle",
    "triangle-susceptibility",
    "correlation-length-fourier"
  ],
  "sourceIds": [
    "nguyen-gap-1987",
    "heydenreich-hofstad"
  ],
  "aliases": [
    "gap exponent",
    "fractional cluster moments",
    "subcritical volume cutoff",
    "large cluster density"
  ],
  "prototypeUses": []
}
---

<p>In mean-field percolation, the $r$th moment of the cluster volume has order $\chi^{2r-1}$ for $r>1/2$, where $\chi$ is the <a href="/articles/susceptibility/">susceptibility</a>. The scale $\chi^2$ is the volume cutoff: below a fixed multiple of this scale the cluster tail has order $n^{-1/2}$, and above it an exponential factor bounds the tail. At moment order $1/2$ the divergence is logarithmic; smaller positive moments remain bounded.</p>

<p>Nguyen's work on gap exponents under the <a href="/articles/triangle-condition/">triangle condition</a> dates to 1987 [@nguyen-gap-1987]. The bond-percolation estimates here follow from a cubic lower bound on the second moment and <a href="/articles/multipoint-trees/">tree-graph upper bounds</a>. Size bias locates a positive amount of mass at volume $\chi^2$, giving moment ratios of that order and, for a fixed small cutoff, a large-cluster density of order $\chi^{-3}$.</p>

## Definitions and setting {#section-setting}

<p>For independent nearest-neighbour bond percolation on $\mathbb Z^d$, write $K_0$ for the <a href="/articles/connectivity/">cluster of the origin</a>, $T_p=|K_0|$, $\chi(p)=\mathbb E_pT_p$, and $p_c$ for the <a href="/articles/criticality/">critical bond probability</a>. Following the degree normalization of the lattice estimates, this article writes $q=2d$ for the degree. The lattice estimates concern $p_c/2\le p<p_c$, together with the stated limits at $p_c$. For the open triangle, write $\Delta_p(z)=\sum_{x,y}\tau_p(0,x)\tau_p(x,y)\tau_p(y,z)$, where $\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$.</p>
<p>The notation $f\asymp_r g$ means upper and lower bounds by positive constants that may depend on $r$; the same convention applies to other subscripts. In the high-dimensional estimates these constants are uniform over $d\ge d_0$ and the stated parameter interval. The finite-triangle variant has model-dependent constants. For the double factorial in the moment bounds, $(-1)!!=1$.</p>

## Statements {#section-statements}

<h3 id="section-moment-comparison">Higher-moment comparison</h3>
<a id="tag-2DZD" data-assertion="proposition" data-title="A cubic second moment and tree-graph upper bounds determine all higher moments"></a>
<p>Let $T$ be positive integer-valued, with $\chi=\mathbb ET<\infty$. Suppose $0<\alpha\le1$ and</p>
<div class="math-display">$$\mathbb ET^2\ge\alpha\chi^3,\qquad
\mathbb ET^k\le(2k-3)!!\,\chi^{2k-1}\quad(k=1,2,\ldots).$$</div>
<p>Put $a=\mathbb ET^2/\chi$ and $B=24/\alpha^2$. Then</p>
<div class="math-display">$$\mathbb P(a/2\le T\le B\chi^2)\ge\frac{\alpha^4}{576\chi}.$$</div>
<p>For every fixed real $r\ge1$,</p>
<div class="math-display">$$\mathbb ET^r\asymp_{\alpha,r}\chi^{2r-1},\qquad
\frac{\mathbb ET^{r+1}}{\mathbb ET^r}\asymp_{\alpha,r}\chi^2.$$</div>

<h3 id="section-lattice-gap">Lattice gap exponent</h3>
<a id="tag-36ZQ" data-assertion="theorem" data-title="The high-dimensional lattice has a dimension-uniform cubic moment and gap scale"></a>
<p>There is $d_0<\infty$ such that independent nearest-neighbour bond percolation on $\mathbb Z^d$ in every $d\ge d_0$ satisfies the following estimates, uniformly for $p_c/2\le p<p_c$. Write $T_p=|K_0|$, $\chi(p)=\mathbb E_pT_p$, $q=2d$, and let $p_c$ be the critical bond probability. Then</p>
<div class="math-display">$$\frac18\chi(p)^3\le\mathbb E_pT_p^2\le\chi(p)^3,\qquad
\frac1{q(p_c-p)}\le\chi(p)\le\frac2{q(p_c-p)}.$$</div>
<p>Consequently, for every fixed real $r\ge1$,</p>
<div class="math-display">$$\mathbb E_pT_p^r\asymp_r\chi(p)^{2r-1}
\asymp_r[q(p_c-p)]^{-(2r-1)},\qquad
\frac{\mathbb E_pT_p^{r+1}}{\mathbb E_pT_p^r}\asymp_r[q(p_c-p)]^{-2}.$$</div>
<p>For each such fixed dimension, the subcritical gap exponent is therefore two, in the bounded-ratio sense.</p>

<h3 id="section-cutoff-tail">Cutoff tail and fractional moments</h3>
<a id="tag-76EV" data-assertion="theorem" data-title="The susceptibility-squared cutoff gives real moment orders and the half-order logarithm"></a>
<p>For independent nearest-neighbour bond percolation on $\mathbb Z^d$, there is $d_0<\infty$ such that the following holds uniformly for $d\ge d_0$ and $p_c/2\le p<p_c$, where $p_c$ is the critical bond probability, $T_p=|K_0|$ and $\chi(p)=\mathbb E_pT_p$. There are absolute $c,C>0$ such that, for every integer $n\ge1$,</p>
<div class="math-display">$$\mathbb P_p(T_p\ge n)\le Cn^{-1/2}\exp\!\left[-\frac{n}{4\chi(p)^2}\right],\qquad
\mathbb P_p(T_p\ge n)\ge cn^{-1/2}\quad\left(n\le\frac{\chi(p)^2}{16}\right).$$</div>
<p>For every fixed real $r>0$, these imply</p>
<div class="math-display">$$\mathbb E_pT_p^r\asymp_r
\begin{cases}
\chi(p)^{2r-1},&r>1/2,\\
\log(e\chi(p)),&r=1/2,\\
1,&0<r<1/2.
\end{cases}$$</div>
<p>For $0<r<1/2$ and fixed $d\ge d_0$, these moments converge to the finite critical moment as $p\uparrow p_c$. In particular the gap comparison with $\chi^2$ holds for every $r>1/2$. At $r=1/2$ the ratio instead has order $\chi^2/\log(e\chi)$, and for $0<r<1/2$ it has order $\chi^{2r+1}$.</p>

<h3 id="section-large-cluster-density">Large finite-cluster density</h3>
<a id="tag-EKKI" data-assertion="proposition" data-title="A fixed lower cutoff has root probability of order inverse susceptibility and cluster density of cubic order"></a>
<p>For independent nearest-neighbour bond percolation on $\mathbb Z^d$, there is $d_0<\infty$ such that the following holds uniformly for $d\ge d_0$ and $p_c/2\le p<p_c$. Write $T_p=|K_0|$, $\chi(p)=\mathbb E_pT_p$, $q=2d$, and let $p_c$ be the critical bond probability. Fix $0<u\le1/16$. Then</p>
<div class="math-display">$$\mathbb P_p(T_p\ge u\chi(p)^2)\asymp_u\chi(p)^{-1},\qquad
\mathbb E_p[T_p^{-1};\ T_p\ge u\chi(p)^2]\asymp_u\chi(p)^{-3}.$$</div>
<p>The second quantity is the expected number per vertex of clusters of size at least $u\chi(p)^2$, with each finite cluster counted once. It therefore has order $[q(p_c-p)]^3$.</p>

## Examples {#section-examples}

<p><em>High-dimensional nearest-neighbour percolation.</em> The <a href="#section-lattice-gap">lattice gap theorem</a> gives the abstract moment comparison with $\alpha=1/8$ throughout $p_c/2\le p<p_c$ for $d\ge d_0$. Its second-moment band has upper endpoint $1536\chi^2$ and probability at least $1/(1536^2\chi)$, the constants used in the <a href="#section-cutoff-tail">cutoff theorem</a>.</p>
<p><em>The borderline moment.</em> The lattice cutoff theorem gives $\mathbb E_pT_p^{1/2}\asymp\log(e\chi)$, while the moments of every fixed order $0<r<1/2$ converge to their finite critical values. Thus the order $\chi^2$ for successive moment ratios begins above $r=1/2$; at $r=1/2$ the ratio has order $\chi^2/\log(e\chi)$.</p>
<p><em>A finite critical triangle.</em> For a fixed transitive model satisfying the normalized hypotheses of the <a href="#section-finite-triangle-cutoff">finite-triangle theorem</a>, the same moment regimes hold with constants depending on the model. The lower tail holds through $n\le\alpha\chi^2/2$, with $\alpha$ given explicitly in that theorem.</p>

## Idea of the proofs {#section-idea}

<p>The <a href="/articles/multipoint-trees/">tree-graph inequalities</a> bound integer moments above in terms of susceptibility. A lower second moment of cubic order, combined with <a href="/articles/size-biased-laws/">size bias</a>, gives a band of volume comparable to $\chi^2$ and probability comparable to $1/\chi$. Parameter interpolation moves this band to smaller volumes, and tail summation gives the positive moment orders.</p>

## Proofs {#section-proofs}

<p><em>Idea.</em> Under the <a href="/articles/size-biased-laws/">size-biased law</a>, the cubic second moment puts the mean at order $\chi^2$, and the third-moment upper bound controls its second moment. Paley–Zygmund and Markov isolate a band at that scale; undoing size bias gives its probability under the original law.</p>
:::details Proof of the moment comparison
<a id="proof-moment-comparison"></a>
<p>Under the <a href="/tag/6L9Z/">size-biased law</a>, $\widehat{\mathbb E}T=a\in[\alpha\chi^2,\chi^2]$ and $\widehat{\mathbb E}T^2\le3\chi^4$. Paley–Zygmund and Markov give</p>
<div class="math-display">$$\widehat{\mathbb P}(T\ge a/2)\ge\frac{\alpha^2}{12},\qquad
\widehat{\mathbb P}(T>B\chi^2)\le\frac1B=\frac{\alpha^2}{24}.$$</div>
<p>On the remaining band, undoing size bias costs at most $B\chi$: since $\mathbb P(A)=\chi\widehat{\mathbb E}[T^{-1}\mathbf1_A]$, its probability is at least $\alpha^2/(24B\chi)$. This proves the first assertion. Its lower endpoint is at least $\alpha\chi^2/2$, so the band also gives the required lower bound for each moment.</p>
<p>For the upper bound, $r=1$ is the definition of $\chi$. If $r>1$, choose an integer $k\ge r$, $k\ge2$, and apply the monotonicity of power means under size bias:</p>
<div class="math-display">$$\mathbb ET^r=\chi\widehat{\mathbb E}T^{r-1}
\le\chi\left(\widehat{\mathbb E}T^{k-1}\right)^{(r-1)/(k-1)}
\le\bigl((2k-3)!!\bigr)^{(r-1)/(k-1)}\chi^{2r-1}.$$</div>
<p>Dividing the two-sided moment bounds proves the ratio assertion.</p>
:::

<p><em>Idea.</em> The small-triangle derivative bound and the <a href="/articles/stopped-exploration/">exploration-score inequality</a> give the cubic lower second moment. Tree-graph bounds give the upper moments, and continuity extends the almost-everywhere lower bound to every subcritical parameter in the interval.</p>
:::details Proof of the lattice gap theorem
<a id="proof-lattice-gap"></a>
<p>The <a href="/articles/completed-fourier-bootstrap/">completed bootstrap</a> and <a href="/tag/C2V4/">bootstrap bound on the triangle coefficient</a> give $qp_c\ge1$ and, after increasing $d_0$,</p>
<div class="math-display">$$\delta=\max_{e\sim0}\Delta_{p_c}(e)\le\frac12.$$</div>
<p>The <a href="/tag/0Y4K/">small-triangle susceptibility theorem</a> gives the displayed susceptibility bounds. In the intensity variable $\beta=-\log(1-p)$, the weighted row sum is $q$ and the same small-triangle argument gives $d\chi/d\beta\ge q(1-\delta)\chi^2$ almost everywhere. The <a href="/tag/4GNM/">exploration-score bound</a> therefore implies</p>
<div class="math-display">$$\mathbb E_pT_p^2\ge\beta q(1-\delta)^2\chi(p)^3\ge\frac18\chi(p)^3$$</div>
<p>almost everywhere on the stated interval: $\beta\ge p\ge p_c/2\ge1/(2q)$. <a href="/articles/sharpness/">Sharpness</a> gives finite susceptibility, and <a href="/tag/Y84V/">tree-graph moment bounds</a> supply every finite moment and its upper bound. The coupling argument in <a href="/tag/IK5Y/">subcritical moment continuity</a>, applied on any compact subcritical interval, makes the first and second moments continuous. The lower inequality thus extends from almost every parameter to every parameter, including $p_c/2$. Apply the <a href="/tag/2DZD/">moment comparison</a> with $\alpha=1/8$.</p>
:::

<p><em>Idea.</em> The critical square-root tail controls volumes below $\chi^2$, while an exponential-moment bound controls larger volumes. For the lower tail, vary the parameter until half the size-biased mean equals the requested volume; then sum the tail with the increments of $n^r$.</p>
:::details Proof of the cutoff and fractional-moment theorem
<a id="proof-cutoff-tail"></a>
<p>The <a href="/tag/74SS/">critical square-root tail bound</a> and monotonicity give $\mathbb P_p(T_p\ge n)\le C_0n^{-1/2}$. The <a href="/tag/0BQB/">weighted exponential estimate</a>, with exponent $1/(4\chi^2)$, gives</p>
<div class="math-display">$$\mathbb P_p(T_p\ge n)\le\frac{\sqrt2\chi}{n}e^{-n/(4\chi^2)}.$$</div>
<p>For $n\ge\chi^2$, its prefactor is at most $\sqrt2/\sqrt n$. For $n\le\chi^2$, the critical upper bound implies the asserted estimate with constant $C_0e^{1/4}$. This proves the upper bound.</p>
<p>For the lower bound write $a(p)=\mathbb E_pT_p^2/\chi(p)$ and $p_0=p_c/2$. The <a href="/tag/2DZD/">moment comparison</a>, with $\alpha=1/8$, gives</p>
<div class="math-display">$$\mathbb P_p(T_p\ge a(p)/2)\ge\frac{c_0}{\chi(p)},\qquad
\frac18\chi(p)^2\le a(p)\le\chi(p)^2,\qquad c_0=\frac1{1536^2}.$$</div>
<p>Also $\chi(p_0)\le4$, and $a$ is continuous. If $a(p_0)/2\le n\le\chi(p)^2/16$, then $a(p)\ge2n$. The intermediate value theorem supplies $p'\in[p_0,p]$ with $a(p')=2n$. At this parameter $\chi(p')\le4\sqrt n$, and monotonicity of the cluster event gives $\mathbb P_p(T_p\ge n)\ge c_0/(4\sqrt n)$. If $n<a(p_0)/2$, use the band bound at $p_0$ instead: it gives at least $c_0/4$, which is sufficient. This proves the lower estimate with $c=c_0/4$.</p>
<p>For the moments use the exact tail-sum identity</p>
<div class="math-display">$$\mathbb E_pT_p^r=\sum_{n\ge1}\bigl[n^r-(n-1)^r\bigr]\mathbb P_p(T_p\ge n).$$</div>
<p><em>Tail summation.</em> For a positive integer-valued variable $X$ and $r>0$, telescoping gives $X^r=\sum_{n\ge1}[n^r-(n-1)^r]\mathbf1_{\{X\ge n\}}$ pointwise. Tonelli gives the displayed moment identity. For $n\ge2$, the mean value theorem gives $n^r-(n-1)^r=r\xi^{r-1}$ for some $n-1<\xi<n$, so this increment is between positive $r$-dependent multiples of $n^{r-1}$; at $n=1$ it equals one.</p>
<p>Put $H=\chi^2\ge1$. The upper-tail contribution from $n\le H$ is bounded by a constant times $\sum_{n\le H}n^{r-3/2}$. Comparison with the integral of $t^{r-3/2}$ on $[1,H]$ bounds this by $H^{r-1/2}$ for $r>1/2$, by $1+\log H$ for $r=1/2$, and by a constant for $r<1/2$. For $n>H$, divide the integers into bands $2^jH<n\le2^{j+1}H$, $j\ge0$. Such a band has at most $2^{j+1}H$ integers, each has $n^{r-3/2}\le C_r(2^jH)^{r-3/2}$, and its exponential factor is at most $e^{-2^j/4}$. The resulting bound is</p>
<div class="math-display">$$C_r H^{r-1/2}\sum_{j\ge0}2^{j(r-1/2)}e^{-2^j/4}.$$</div>
<p>The series converges: the ratio of consecutive terms is $2^{r-1/2}e^{-2^j/4}$ and tends to zero. This gives the required upper bound in all three regimes, since $H^{r-1/2}\le1$ when $r\le1/2$.</p>
<p>For the lower bound, suppose the lower-tail estimate holds through $n\le c_*H$, where $c_*>0$ is fixed. Summing $n^{r-3/2}$ up to $\lfloor c_*H\rfloor$ gives the same three orders when $H$ is sufficiently large. More explicitly, when $r>1/2$ the integers between $c_*H/2$ and $c_*H$ give a constant multiple of $H^{r-1/2}$; when $r=1/2$, the harmonic sum gives a constant multiple of $\log H$; and when $r<1/2$ the term $n=1$ gives one. For bounded $H$, $X\ge1$ gives the lower bound after reducing the constant. In the lattice theorem $c_*=1/16$; in the finite-triangle theorem $c_*=\alpha/2$.</p>
<p>This expansion of the summation step is original to this wiki; proof not independently checked.</p>
<p>For $r<1/2$, the critical square-root tail makes $\mathbb E_{p_c}T_{p_c}^r$ finite. Under the uniform-edge coupling, finite path witnesses give $T_p\uparrow T_{p_c}$ almost surely, so monotone convergence identifies the limit. Dividing the resulting moment estimates proves the final ratio statements.</p>
:::

<p><em>Idea.</em> The size-biased band lies above every fixed cutoff $u\chi^2$ in the stated range, giving the lower bounds. The critical upper tail gives the probability upper bound, and division by cluster size gives the cluster density.</p>
:::details Proof of the large-cluster density bounds
<a id="proof-large-cluster-density"></a>
<p>In the band of the first proposition, with $\alpha=1/8$, one has</p>
<div class="math-display">$$u\chi^2\le a/2\le T\le1536\chi^2,$$</div>
<p>and the band has probability at least $c_0/\chi$. This proves the probability lower bound and, after multiplying by $(1536\chi^2)^{-1}$, the inverse-volume lower bound. The critical upper tail gives $\mathbb P_p(T_p\ge u\chi^2)\le C u^{-1/2}\chi^{-1}$, with the same conclusion when $u\chi^2<1$ by increasing $C$. On the selected event, $T_p^{-1}\le(u\chi^2)^{-1}$, proving the other upper bound.</p>
<p>For the counting interpretation, choose the lexicographically least vertex of each finite cluster. Each vertex of an eligible cluster sends mass $1/T_p$ to this representative. The outgoing mass at the origin is the inverse-volume quantity; the incoming mass is one exactly when the origin represents an eligible cluster. Translation invariance and Tonelli equate their expectations. All clusters are finite below criticality.</p>
:::

## Consequences and applications {#section-consequences}

<p>The <a href="#section-lattice-gap">lattice moment estimates</a> give gap exponent two: successive moments differ by a factor of order $[q(p_c-p)]^{-2}$. The <a href="#section-large-cluster-density">inverse-volume comparison</a> counts clusters above a fixed small multiple of $\chi^2$ with density of order $[q(p_c-p)]^3$.</p>
<p>The <a href="/tag/9TAI/">quantified cutoff theorem</a> gives these moment regimes for every $d\ge10^{11}$ and $p_c/2\le p<p_c$. Its explicit estimates include $\mathbb E|K_0|^2\ge\chi^3/3$ and a lower tail up to $\chi^2/6$.</p>

## Variants and generalisations {#section-variants}

<h3 id="section-finite-triangle-cutoff">Moments under a finite critical triangle</h3>
<a id="tag-7T8L" data-assertion="theorem" data-title="A finite critical triangle gives cubic moments, the susceptibility-squared cutoff and all positive moment orders"></a>
<p>Consider independent bonds on a countable vertex set $V$, with probabilities $1-e^{-\beta J(u,v)}$, where $J$ is nonnegative and symmetric, invariant under a transitive action with the <a href="/tag/N0HM/">mass-transport property</a>, and normalized by $\sum_{v\ne o}J(o,v)=1$. Write $\chi(\beta)=\mathbb E_\beta|K_o|$ and $\tau_\beta(x,y)=\mathbb P_\beta(x\leftrightarrow y)$. Assume that the susceptibility threshold $b=\sup\{\beta\ge0:\chi(\beta)<\infty\}$ is finite and that the critical triangle
$D=\sum_{x,y\in V}\tau_b(o,x)\tau_b(x,y)\tau_b(y,o)$ is finite. Set</p>
<div class="math-display">$$\beta_0=\max\left\{\frac b2,b-\frac1{2D}\right\},\qquad
\alpha=\min\left\{1,\frac1{288b^3D^4}\right\}.$$</div>
<p>For every $\beta_0\le\beta<b$, writing $N=|K_o|$ and $\chi=\chi(\beta)$,</p>
<div class="math-display">$$\alpha\chi^3\le\mathbb E_\beta N^2\le\chi^3.$$</div>
<p>There are $c,C>0$, depending on the model, such that for every such $\beta$ and every integer $n\ge1$,</p>
<div class="math-display">$$\mathbb P_\beta(N\ge n)\le Cn^{-1/2}e^{-n/(4\chi^2)},\qquad
\mathbb P_\beta(N\ge n)\ge cn^{-1/2}\quad\left(n\le\frac\alpha2\chi^2\right).$$</div>
<p>Consequently, for each fixed real $r>0$, uniformly on this parameter interval,</p>
<div class="math-display">$$\mathbb E_\beta N^r\asymp_r
\begin{cases}
\chi^{2r-1},&r>1/2,\\
\log(e\chi),&r=1/2,\\
1,&0<r<1/2.
\end{cases}$$</div>
<p>The ratio $\mathbb E_\beta N^{r+1}/\mathbb E_\beta N^r$ has order $\chi^2$ when $r>1/2$, order $\chi^2/\log(e\chi)$ when $r=1/2$, and order $\chi^{2r+1}$ when $0<r<1/2$. At criticality, $\mathbb E_bN^r<\infty$ holds exactly for $0<r<1/2$, and these finite moments are the limits of the subcritical ones.</p>
<p>For every fixed $0<u\le\alpha/2$, there are also the cutoff comparisons</p>
<div class="math-display">$$\mathbb P_\beta(N\ge u\chi^2)\asymp_u\chi^{-1},\qquad
\mathbb E_\beta[N^{-1};\ N\ge u\chi^2]\asymp_u\chi^{-3}.$$</div>
<p>Constants in these assertions may depend on $b,D$ and the model, as well as the displayed subscripts. For a lattice model satisfying the finite triangle condition, the <a href="/tag/I23O/">lattice finite-triangle theorem</a> converts $\chi$ to order $(p_c-p)^{-1}$. In particular the subcritical gap exponent is two.</p>
<p><em>Idea.</em> The <a href="/articles/triangle-susceptibility/">finite-triangle susceptibility bound</a> makes the corrected derivative inequality quadratic near the endpoint. The exploration-score argument then gives a cubic second moment, allowing the same size-biased band, parameter interpolation and tail summation to apply with model-dependent constants.
</p>
:::details Proof of the finite-triangle moment and cutoff theorem
<p>The <a href="/tag/ADWR/">finite-triangle susceptibility and tail theorem</a> gives $\chi(\beta)\ge(b-\beta)^{-1}\ge2D$ for $\beta\ge\beta_0$. The corrected quadratic bound therefore implies</p>
<div class="math-display">$$\chi'(\beta)\ge\frac{\chi(\beta)^2}{12b^2D^2}$$</div>
<p>almost everywhere on $(\beta_0,b)$. The weight row is one. Apply the <a href="/tag/4GNM/">exploration-score inequality</a> with $c_*=1/(12b^2D^2)$ to obtain</p>
<div class="math-display">$$\mathbb E_\beta N^2\ge\beta c_*^2\chi(\beta)^3
\ge\frac{\chi(\beta)^3}{288b^3D^4}$$</div>
<p>almost everywhere. The <a href="/tag/Y84V/">tree-graph bounds</a> give all upper moments, and <a href="/tag/IK5Y/">subcritical moment continuity</a> extends the lower inequality to every parameter in the stated interval, including $\beta_0$.</p>
<p>Put $a(\beta)=\mathbb E_\beta N^2/\chi(\beta)$, $B=24/\alpha^2$ and $c_0=\alpha^4/576$. The <a href="/tag/2DZD/">size-biased band estimate</a> gives</p>
<div class="math-display">$$\alpha\chi(\beta)^2\le a(\beta)\le\chi(\beta)^2,\qquad
\mathbb P_\beta\bigl(a(\beta)/2\le N\le B\chi(\beta)^2\bigr)\ge\frac{c_0}{\chi(\beta)}.$$</div>
<p>If $a(\beta_0)/2\le n\le\alpha\chi(\beta)^2/2$, continuity supplies $\beta'\in[\beta_0,\beta]$ with $a(\beta')=2n$. At that parameter $\chi(\beta')\le\sqrt{2n/\alpha}$. Monotonicity of the cluster event yields the lower tail with constant $c_0\sqrt{\alpha/2}$. For $n<a(\beta_0)/2$, the band estimate at $\beta_0$ gives a lower bound $c_0/\chi(\beta_0)$, which suffices after reducing $c$. </p>
<p>The <a href="/tag/ADWR/">finite-triangle susceptibility and tail theorem</a> and monotonicity give $\mathbb P_\beta(N\ge n)\le C_0n^{-1/2}$. The <a href="/tag/0BQB/">weighted exponential estimate</a> gives the additional bound</p>
<div class="math-display">$$\mathbb P_\beta(N\ge n)\le\frac{\sqrt2\chi}{n}e^{-n/(4\chi^2)}.$$</div>
<p>Use this for $n\ge\chi^2$ and the critical bound for $n\le\chi^2$; $C=\max\{\sqrt2,C_0e^{1/4}\}$ works. The tail-summation argument in the <a href="#proof-cutoff-tail">proof of the lattice cutoff theorem</a>, with $c_*=\alpha/2$, applies here. Summing the tails with increments $n^r-(n-1)^r\asymp_r n^{r-1}$ gives the three moment regimes: the sum up to order $\chi^2$ is a power, a logarithm or a bounded sum according as $r$ is above, at or below $1/2$, and the exponential tail bounds the remainder. Bounded values of $\chi$ are covered by $N\ge1$. Dividing these comparisons gives the ratios. The two-sided critical square-root tail gives the stated criterion for finite critical moments; finite path witnesses and monotone convergence identify their subcritical limits.</p>
<p>Finally, for $u\le\alpha/2$ the entire size-biased band lies in $\{N\ge u\chi^2\}$. It gives the probability lower bound and, using $N\le B\chi^2$, the inverse-volume lower bound. The critical upper tail gives the probability upper bound of order $u^{-1/2}\chi^{-1}$, while $N^{-1}\le(u\chi^2)^{-1}$ on this event gives the other upper bound. On the lattice the inverse-volume expectation is the large-cluster count per vertex by the mass-transport argument in the <a href="/tag/EKKI/">large-cluster density identity</a>.</p>
:::

## History and attribution {#section-history}

<p>Nguyen studied gap exponents for site percolation under the triangle condition in 1987 [@nguyen-gap-1987]. Heydenreich–van der Hofstad give the lattice moment-gap conclusion in their high-dimensional survey [@heydenreich-hofstad, Theorem 11.1 and (11.1.2)]. The bond-model arguments here use the exploration-score inequality and tree-graph estimates; the real-order size-biased comparison, fractional moments, logarithmic borderline, and fixed-cutoff inverse-volume comparisons are deductions in this wiki.</p>
<p>The finite-triangle variant follows the corrected boundary inequality and susceptibility–tail comparison, followed by the same score and size-biased arguments. Its constants depend on the model; the high-dimensional lattice estimates have constants uniform in the dimension.</p>

## References {#section-references}

<p>B. G. Nguyen, <em>Gap exponents for percolation processes with triangle condition</em>, Journal of Statistical Physics 49 (1987), 235–243 [@nguyen-gap-1987]. M. Heydenreich and R. van der Hofstad, <em>Progress in High-Dimensional Percolation and Random Graphs</em>, Springer, 2017 [@heydenreich-hofstad].</p>
