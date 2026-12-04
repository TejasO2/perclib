---
{
  "id": "critical-random-graph-clusters",
  "title": "Critical Erdős–Rényi components",
  "subtitle": "Exploration, progeny tails and the two-thirds scale",
  "kind": "theorem",
  "category": "Critical phenomena",
  "summary": "A stopped exploration comparison and uniform binomial progeny bounds give critical cluster tails. Counting vertices in large components then proves tightness of the largest component and its reciprocal on the two-thirds scale.",
  "context": [
    "Independent bond percolation on the complete graph with vertex set $[n]$.",
    "The root component includes its root. Total branching-process progeny may be infinite.",
    "In critical-window statements, $p_n=(1+\\theta n^{-1/3})/n$, with fixed $\\theta\\in\\mathbb R$ and $n$ sufficiently large that this is a probability."
  ],
  "related": [
    "finite-random-graphs",
    "branching-processes",
    "cluster-partitions",
    "universal-tightness"
  ],
  "sourceIds": [
    "heydenreich-hofstad"
  ],
  "aliases": [
    "Erdos Renyi",
    "critical random graph",
    "largest critical component",
    "binomial progeny"
  ],
  "prototypeUses": []
}
---

<p>In the <a href="/articles/finite-random-graphs/">Erdős–Rényi random graph</a> $G(n,p)$, the critical window has width $n^{-4/3}$ around $p=1/n$. At $p_n=(1+\theta n^{-1/3})/n$ with fixed $\theta$, the largest component has size of order $n^{2/3}$: both its size divided by $n^{2/3}$ and the reciprocal of this ratio are tight. The root-cluster tail has square-root order up to any fixed multiple of that volume scale.</p>

<p>A queue exploration compares a component with the total progeny of <a href="/articles/branching-processes/">binomial Galton–Watson processes</a>. Near mean one, their progeny tails have square-root order. Counting vertices in large components and using the <a href="/articles/cluster-partitions/">cluster-covariance bound</a> then gives the largest-component estimates. Heydenreich–van der Hofstad present this exploration approach in their 2017 survey [@heydenreich-hofstad, Section 13.1].</p>

## Definitions and setting {#section-setting}

<p>The graph $G(n,p)$ has vertex set $[n]=\{1,\ldots,n\}$ and each unordered pair of distinct vertices is an edge independently with probability $p$. Write $K_v$ for the <a href="/articles/connectivity/">component of $v$</a>, including $v$ itself, and $L_1=\max_v|K_v|$ for the largest component size. The susceptibility of $G(n,p)$ is $\chi_n(p)=\mathbb E_p|K_1|$.</p>
<p>For an integer $m\ge0$, let $T_m$ be the total progeny of a <a href="/articles/branching-processes/">Galton–Watson process</a> started from one individual with offspring law $\operatorname{Bin}(m,p)$. It includes the initial individual and may be infinite; $T_0=1$.</p>
<p>In the critical window, $p_n=(1+\theta n^{-1/3})/n$, with fixed $\theta\in\mathbb R$ and $n$ sufficiently large that $p_n\in[0,1]$. Write $a_+=\max\{a,0\}$. Constants and thresholds are uniform in the additional tail parameters exactly as specified in each statement.</p>

## Statements {#section-statements}

<h3 id="section-exploration">Exploring a component</h3>
<a id="tag-0K60" data-assertion="proposition" data-title="A component is sandwiched between binomial progeny tails up to a stopping size"></a>
<p>Let $G(n,p)$ have independent edges of probability $p\in[0,1]$ on $[n]$, where $n\ge1$, and let $K_1$ be the component of vertex $1$. Let $T_m$ be the total progeny, possibly infinite, of a Galton–Watson process started from one individual with offspring law $\operatorname{Bin}(m,p)$, with $T_0=1$. For every integer $1\le k\le n$,</p>
<div class="math-display">$$\mathbb P(T_{n-k}\ge k)\le\mathbb P(|K_1|\ge k)\le\mathbb P(T_n\ge k).$$</div>
<p>In fact, $|K_1|$ is stochastically dominated by $T_n$.</p>


<h3 id="section-progeny">Uniform progeny estimates near mean one</h3>
<a id="tag-L3AK" data-assertion="theorem" data-title="Uniform square-root progeny tails for near-critical binomial offspring"></a>
<p>Let $m\ge2$ be an integer, $0<p\le1/4$, and $\lambda=mp\in[1/2,3/2]$. Let $T_m$ be the total progeny, possibly infinite, of a Galton–Watson process started from one individual with offspring law $\operatorname{Bin}(m,p)$. There is a universal $C<\infty$ such that, for every integer $k\ge1$,</p>
<div class="math-display">$$\mathbb P(T_m\ge k)\le4(\lambda-1)_++\frac C{\sqrt k}.$$</div>
<p>For each $M\ge0$ there is $c_M>0$, independent of $m,p,k$, such that</p>
<div class="math-display">$$k(\lambda-1)^2\le M\quad\Longrightarrow\quad
\mathbb P(T_m\ge k)\ge\frac{c_M}{\sqrt k}.$$</div>


<h3 id="section-tails">Root-cluster tails in the critical window</h3>
<a id="tag-Y0FX" data-assertion="theorem" data-title="Critical-window root-cluster tails and susceptibility bounds in the complete graph"></a>
<p>Fix $\theta\in\mathbb R$ and put $p_n=(1+\theta n^{-1/3})/n$. In the random graph $G(n,p_n)$, with independent edges on $[n]$, let $K_1$ be the component of vertex $1$. There is a universal $C$ such that, for all sufficiently large $n$ and every integer $k\ge1$,</p>
<div class="math-display">$$\mathbb P_{p_n}(|K_1|\ge k)
\le C\left(\theta_+n^{-1/3}+k^{-1/2}\right).$$</div>
<p>For each fixed $r>0$, there are $c(r,\theta)>0$ and $n_0(r,\theta)$ such that, for $n\ge n_0(r,\theta)$ and integers $1\le k\le rn^{2/3}$,</p>
<div class="math-display">$$\mathbb P_{p_n}(|K_1|\ge k)\ge c(r,\theta)k^{-1/2}.$$</div>
<p>The same positive constant $c(1,\theta)$ and threshold $n_0(1,\theta)$ work for every $0<r\le1$. In particular, for some $c_\theta>0$ and all sufficiently large $n$,</p>
<div class="math-display">$$\chi_n(p_n):=\mathbb E_{p_n}|K_1|\ge c_\theta n^{1/3}.$$</div>
<p>If $\theta<0$, then whenever $p_n\in[0,1]$ one also has $\chi_n(p_n)\le n^{1/3}/|\theta|$.</p>


<h3 id="section-largest">The largest component</h3>
<a id="tag-38XP" data-assertion="theorem" data-title="The largest critical Erdős–Rényi component and its reciprocal are tight on the two-thirds scale"></a>
<p>Let $G(n,p_n)$ be the random graph with independent edges on $[n]$, let $K_v$ be its component at $v$, and put $L_1=\max_{v\in[n]}|K_v|$. For each fixed $\theta\in\mathbb R$, there are $b_\theta<\infty$ and $n_0(\theta)$ such that, for all $n\ge n_0(\theta)$ and all real $A\ge1$,</p>
<div class="math-display">$$\mathbb P_{p_n}\bigl(A^{-1}n^{2/3}\le L_1\le An^{2/3}\bigr)
\ge1-\frac{b_\theta}{A},\qquad p_n=\frac{1+\theta n^{-1/3}}n.$$</div>


## Examples {#section-examples}

<p><em>The centre of the window.</em> With $\theta=0$, the parameter is $p_n=1/n$. The <a href="#section-tails">root-tail theorem</a> gives square-root order for $1\le k\le rn^{2/3}$ at each fixed $r>0$, and the <a href="#section-largest">largest-component theorem</a> gives the two-thirds scale.</p>
<p><em>The negative side.</em> For $\theta<0$, the upper comparison process has mean $np_n<1$, so its finite expected total progeny gives the susceptibility upper bound $\chi_n(p_n)\le n^{1/3}/|\theta|$. The lower-tail proof for the largest component uses this side of the window at $\theta'=\min(\theta,-1)$, then transfers the bound by the <a href="/articles/product-model/">monotone coupling</a>.</p>
<p><em>The first volume threshold.</em> For $k=1$, the component and both comparison progenies contain their roots, so all three probabilities in the <a href="#section-exploration">exploration sandwich</a> equal one. For $k=n\ge2$, the lower comparison is $T_0=1<k$, so the lower bound is trivial.</p>

## Idea of the proofs {#section-idea}

<p>Exploration transfers branching-process tail estimates to root components. The <a href="/articles/cluster-partitions/">component partition</a> then converts a root-tail estimate into a mean count of vertices in large components, and its covariance estimate bounds the variance of that count. The resulting first- and second-moment arguments give the upper and lower largest-component tails.</p>

## Proofs {#section-proofs}

<p><em>Idea.</em> Reveal fresh Bernoulli bonds when each queued vertex is processed. A row of $n$ trials dominates its discoveries, while the first $n-k$ trials give a lower comparison until $k$ vertices have been discovered.</p>
:::details Proof of the exploration sandwich
<p>Start with vertex $1$ in a queue. At each step remove its first vertex and reveal its bonds to all vertices not yet discovered, adding the open neighbours to the queue. No such bond has been tested before: earlier tests had an already processed endpoint. Conditional on the past, these tests are fresh independent Bernoulli variables with parameter $p$.</p>
<p>Use an independent row of $n$ Bernoulli variables at each step, assigning the first $U$ entries to the $U$ undiscovered vertices in their fixed order. The number of new discoveries is at most the whole row sum. The queue with whole-row increments is a Galton–Watson queue with offspring law $\operatorname{Bin}(n,p)$, and cannot empty before the component queue. This proves the full upper domination, including the possible value $T_n=\infty$.</p>
<p>For the lower bound, stop the component exploration as soon as it has discovered at least $k$ vertices. Before this stopping time, $U\ge n-k$; the first $n-k$ entries in each fresh row therefore give a smaller Galton–Watson queue. If the component queue empties before discovering $k$ vertices, the smaller queue must already have emptied, with fewer than $k$ individuals in total. Thus $T_{n-k}\ge k$ forces $|K_1|\ge k$. For $k=1$ all three variables are at least one, so both bounds are equalities.</p>
:::

<p><em>Idea.</em> <a href="/tag/RL1L/">Dwass’s formula</a> reduces finite progeny probabilities to binomial atoms. Fourier inversion bounds these atoms above, Stirling’s inequalities bound them below near the mean, and the extinction fixed-point equation bounds the remaining survival mass.</p>
:::details Proof of the near-critical progeny estimates
<p>By <a href="/tag/RL1L/">Dwass's formula</a>,</p>
<div class="math-display">$$\mathbb P(T_m=\ell)=\frac1\ell\mathbb P\bigl(\operatorname{Bin}(m\ell,p)=\ell-1\bigr).$$</div>
<p>A binomial variable $B\sim\operatorname{Bin}(N,p)$ has largest atom at most $C[Np(1-p)]^{-1/2}$. Indeed, Fourier inversion and</p>
<div class="math-display">$$|1-p+pe^{it}|^N
\le\exp\{-2Np(1-p)\sin^2(t/2)\}
\le\exp\{-2Np(1-p)t^2/\pi^2\},\qquad |t|\le\pi,$$</div>
<p>bound each atom by a Gaussian integral. Here $m\ell p(1-p)\ge3\ell/8$, so $\mathbb P(T_m=\ell)\le C\ell^{-3/2}$ and the sum over $\ell\ge k$ is at most $C/\sqrt k$.</p>
<p>The remaining mass is survival. Let $\rho=\mathbb P(T_m=\infty)$. The <a href="/tag/BFM4/">extinction criterion</a> gives $\rho=0$ when $\lambda\le1$; the law is nondegenerate and has a zero-offspring atom. When $\rho>0$, its fixed-point equation is $1-\rho=(1-p\rho)^m$, and $\rho<1$. Therefore</p>
<div class="math-display">$$\rho+\frac{\rho^2}{2}\le-\log(1-\rho)
=-m\log(1-p\rho)
\le\lambda \rho+\frac{\lambda p}{2(1-p)}\rho^2
\le\lambda \rho+\frac{\rho^2}{4}.$$</div>
<p>Subtracting $\rho+\rho^2/4$ gives $\rho^2/4\le(\lambda-1)\rho$. Since $\rho>0$, division by $\rho$ gives $\rho\le4(\lambda-1)$ and proves the upper bound.</p>
<p>For the lower bound, suppose first that $k\ge2$ and take $k\le\ell\le2k-1$. Put $N=m\ell$, $j=\ell-1$ and $u=j/N$. Stirling's inequalities give an absolute $c>0$ for which</p>
<div class="math-display">$$\mathbb P(\operatorname{Bin}(N,p)=j)
\ge\frac{c}{\sqrt{Nu(1-u)}}\exp\{-ND(u\Vert p)\},$$</div>
<p>where $D(u\Vert p)=u\log(u/p)+(1-u)\log((1-u)/(1-p))$. Both $j$ and $N-j$ are positive. The inequality $\log x\le x-1$ gives $D(u\Vert p)\le u(u/p-1)+(1-u)((1-u)/(1-p)-1)=(u-p)^2/[p(1-p)]$. Hence</p>
<div class="math-display">$$D(u\Vert p)\le\frac{(u-p)^2}{p(1-p)},\qquad
ND(u\Vert p)\le\frac{(\ell-1-\lambda\ell)^2}{\lambda\ell(1-p)}
\le C\bigl(\ell^{-1}+\ell(\lambda-1)^2\bigr)\le C(1+2M).$$</div>
<p>Also $Nu(1-u)\le\ell$. Consequently, Dwass's formula gives $\mathbb P(T_m=\ell)\ge c_M\ell^{-3/2}$ throughout this interval. Summing its $k$ terms gives at least $c_M k(2k)^{-3/2}$, proving the lower bound after adjusting $c_M$. Decreasing $c_M$ if necessary also covers $k=1$, since $T_m\ge1$ always.</p>
<p>These expanded algebraic steps are original to this wiki; proof not independently checked.</p>
:::

<p><em>Idea.</em> The upper comparison has offspring mean $np_n$, within order $n^{-1/3}$ of one. The lower comparison has mean $(n-k)p_n$; for $k$ of order at most $n^{2/3}$, its squared deviation from one times $k$ is bounded, so the uniform progeny lower bound applies.</p>
:::details Proof of the critical-window root estimates
<p>Apply the upper exploration bound with $m=n$. Its offspring mean is $1+\theta n^{-1/3}$, which lies in $[1/2,3/2]$ for large $n$, and $p_n\le1/4$. The progeny estimate proves the upper tail, including $k>n$ where the component probability is zero.</p>
<p>For the lower bound, use $m=n-k$. For fixed $r,\theta$ and $k\le rn^{2/3}$, large $n$ ensures $m\ge n/2\ge2$ and</p>
<div class="math-display">$$\lambda=(n-k)p_n=1+\theta n^{-1/3}-\frac{k}{n}(1+\theta n^{-1/3}),\qquad
|\lambda-1|\le(|\theta|+2r)n^{-1/3}.$$</div>
<p>Thus $\lambda\in[1/2,3/2]$ and $k(\lambda-1)^2\le r(|\theta|+2r)^2$. The lower progeny estimate and stopped exploration give the claimed tail. Taking $r=1$ also proves the uniform assertion for smaller $r$.</p>
<p>Summing the lower tail for $1\le k\le\lfloor n^{2/3}\rfloor$ gives the susceptibility lower bound. If $\theta<0$, upper domination and the <a href="/tag/UKY4/">mean total-progeny formula</a> give</p>
<div class="math-display">$$\chi_n(p_n)\le\mathbb E T_n
=\frac1{1-np_n}=\frac{n^{1/3}}{|\theta|}.$$</div>
<p>The endpoint $p_n=0$ also satisfies this identity.</p>
:::

<p><em>Idea.</em> Count vertices in components above a threshold. Markov’s inequality and the root upper tail bound the largest component above; the <a href="/tag/25Z4/">cluster-covariance theorem</a> and the root lower tail control the chance that the count is zero on the negative side of the window, and monotonicity extends that estimate to all fixed $\theta$.</p>
:::details Proof of largest-component tightness
<p>For an integer $k\ge1$, count vertices in components of size at least $k$:</p>
<div class="math-display">$$Z_{\ge k}=\sum_{v=1}^n\mathbf1_{\{|K_v|\ge k\}},\qquad
L_1=\max_v|K_v|.$$</div>
<p>A component of size at least $k$ contributes all its vertices, so $\{L_1\ge k\}=\{Z_{\ge k}\ge k\}$ and $\{L_1<k\}=\{Z_{\ge k}=0\}$. Vertex symmetry gives $\mathbb E Z_{\ge k}=n\mathbb P(|K_1|\ge k)$. Taking $F(a)=G(a)=\mathbf1_{\{a\ge k\}}$ in <a href="/tag/25Z4/">the cluster-covariance theorem</a> yields</p>
<div class="math-display">$$\operatorname{Var}(Z_{\ge k})
\le\mathbb E\sum_{C}|C|^2\mathbf1_{\{|C|\ge k\}}
=n\mathbb E[|K_1|\mathbf1_{\{|K_1|\ge k\}}]
\le n\chi_n(p).$$</div>
<p>The sum is over components, each counted once. The first inequality also holds without vertex symmetry, with the middle expression replaced by $\sum_v\mathbb E[|K_v|\mathbf1_{\{|K_v|\ge k\}}]$.</p>
<p>For the upper tail take $k=\lfloor An^{2/3}\rfloor+1$. If $k>n$ the event is empty; otherwise Markov's inequality and the root-tail bound give</p>
<div class="math-display">$$\mathbb P_{p_n}(L_1>An^{2/3})
\le\frac n k\mathbb P_{p_n}(|K_1|\ge k)
\le C\left(\frac{\theta_+}{A}+A^{-3/2}\right).$$</div>
<p>For the lower tail put $\theta'=\min(\theta,-1)$ and $p_n'=(1+\theta'n^{-1/3})/n$. Coupling every edge by the same uniform random variable makes $L_1$ at $p_n$ at least its value at $p_n'$. It therefore suffices to work at $p_n'$, where $\chi_n(p_n')\le n^{1/3}$.</p>
<p>Write $a=A^{-1}n^{2/3}$. If $a\le1$, the event $L_1<a$ is empty. Otherwise let $k=\lceil a\rceil$, so $k\le2a\le2n^{2/3}$. The lower root-tail bound with $r=2$ and the variance estimate imply</p>
<div class="math-display">$$\mathbb E_{p_n'}Z_{\ge k}\ge\frac{cn}{\sqrt k}
\ge\frac c{\sqrt2}A^{1/2}n^{2/3},\qquad
\operatorname{Var}_{p_n'}(Z_{\ge k})\le n^{4/3}.$$</div>
<p>Since $L_1<a$ is equivalent to $Z_{\ge k}=0$, Chebyshev's inequality gives</p>
<div class="math-display">$$\mathbb P_{p_n'}(L_1<a)
\le\frac{\operatorname{Var}_{p_n'}(Z_{\ge k})}{(\mathbb E_{p_n'}Z_{\ge k})^2}
\le\frac2{c^2A}.$$</div>
<p>The choices of $n_0$ and $c=c(2,\theta')$ do not depend on $A$. Combining the tails proves the theorem.</p>
:::

## Consequences and applications {#section-consequences}

<p>The <a href="#section-largest">two-sided tightness bound</a> quantifies the two-thirds component scale in the <a href="/tag/F9EV/">finite-random-graph overview</a>. The <a href="#section-tails">root-tail theorem</a> gives a susceptibility lower bound of order $n^{1/3}$ throughout the critical window, and a matching upper bound on its negative side.</p>

## History and attribution {#section-history}

<p>Heydenreich–van der Hofstad give the exploration sandwich, near-critical binomial progeny estimates and critical-window component bounds in their 2017 survey [@heydenreich-hofstad, Section 13.1, Theorem 13.1, Proposition 13.3 and Lemma 13.4]. The largest-component argument here combines the root tails with the <a href="/tag/25Z4/">cluster-covariance bound</a>, using a negative-window parameter for the lower-tail estimate. Dwass's formula supplies the relation between total progeny and binomial atoms.</p>

## References {#section-references}

<p>M. Heydenreich and R. van der Hofstad, <em>Progress in High-Dimensional Percolation and Random Graphs</em>, Springer, 2017 [@heydenreich-hofstad].</p>
