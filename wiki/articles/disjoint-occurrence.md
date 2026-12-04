---
{
  "id": "disjoint-occurrence",
  "title": "Disjoint occurrence",
  "subtitle": "Separate finite witnesses for simultaneous events",
  "kind": "definition",
  "category": "Foundations",
  "summary": "Disjoint finite certificates distinguish separate witnesses from simultaneous occurrence, and commute with restriction to a set of coordinates.",
  "context": [],
  "related": ["product-model", "connectivity", "harris-inequality", "russo-formula"],
  "sourceIds": ["hutchcroft-book", "perclib-disjoint-certificates", "perclib-disjoint-algebra", "perclib-cylinder-disjoint", "perclib-bk-endpoints"],
  "aliases": ["BK", "finite certificate", "forcing", "open witness", "disjoint occurrence"],
  "prototypeUses": []
}
---

<p>Two events occur disjointly if there are disjoint finite sets of coordinates whose values force the respective events. In <a href="/articles/connectivity/">bond percolation</a>, two connections occur disjointly when they can be witnessed by edge-disjoint open paths, which may meet at vertices.</p>
<p>Disjoint occurrence is the event operation in the <a href="/articles/bk-inequality/">van den Berg–Kesten inequality</a>. For increasing events, each witness can consist entirely of open coordinates. This description makes it possible to combine several witnesses and to restrict the operation to a subgraph.</p>

## Definitions and setting {#section-certificates}

<a id="tag-OQN6" data-assertion="definition" data-title="Finite forcing certificates and disjoint occurrence"></a><p>Let $I$ be an arbitrary coordinate set and write a configuration $\omega$ as the subset of open coordinates. For an event $A\subseteq\{0,1\}^I$, a finite set $F\subseteq I$ is a certificate for $A$ at $\omega$ if every configuration agreeing with $\omega$ on $F$ belongs to $A$. Thus a certificate specifies both the open and the closed coordinates of $\omega$ in $F$, and must force $A$ regardless of all other coordinates. The <em>disjoint occurrence</em> $A\circ B$ consists of configurations admitting disjoint finite certificates for $A$ and $B$.</p><p>For bond percolation, the coordinates are edges. The certificates must be edge-disjoint; they may meet at vertices.</p>

## Statements {#section-statements}

<a id="tag-X7ET" data-assertion="proposition" data-title="Containment, symmetry and monotonicity of disjoint occurrence"></a><p>For events $A,B,C,D$ on $\{0,1\}^I$, with $I$ arbitrary,</p><div class="math-display">$$A\circ B\subseteq A\cap B,\qquad A\circ B=B\circ A.$$</div><p>If $A\subseteq C$ and $B\subseteq D$, then $A\circ B\subseteq C\circ D$.</p>

<h3 id="section-open-witnesses">Increasing events</h3>
<a id="tag-HRBD" data-assertion="proposition" data-title="Open-witness characterization and increasingness"></a><p>If $A$ and $B$ are increasing events on $\{0,1\}^I$ for an arbitrary coordinate set $I$, then $\omega\in A\circ B$ precisely when there are finite disjoint sets $F,H\subseteq\omega$ such that $F\in A$ and $H\in B$, where $F$ and $H$ are regarded as configurations with every other coordinate closed. In particular, $A\circ B$ is increasing.</p>

<h3 id="section-algebra">Unions and repeated occurrence</h3>
<a id="tag-17DW" data-assertion="proposition" data-title="Distribution over unions of increasing events"></a><p>For increasing events $A,B,C$ on $\{0,1\}^I$, with $I$ arbitrary,</p><div class="math-display">$$(A\cup B)\circ C=(A\circ C)\cup(B\circ C),\qquad A\circ(B\cup C)=(A\circ B)\cup(A\circ C).$$</div>

<a id="tag-HP3X" data-assertion="proposition" data-title="Triple open witnesses and associativity"></a><p>For increasing events $A,B,C$ on $\{0,1\}^I$, with $I$ arbitrary, membership in $(A\circ B)\circ C$ is equivalent to the existence of three pairwise disjoint finite sets $F,H,K\subseteq\omega$ with $F\in A$, $H\in B$, and $K\in C$. Consequently</p><div class="math-display">$$(A\circ B)\circ C=A\circ(B\circ C).$$</div>

<h3 id="section-restriction">Restriction to a set of coordinates</h3>
<a id="tag-VMVX" data-assertion="proposition" data-title="Disjoint occurrence commutes with coordinate restriction"></a><p>Let $I$ be a coordinate set and $S\subseteq I$. Write $\rho_S(\omega)=\omega\cap S$, viewed as a configuration on $S$. For arbitrary events $A,B\subseteq\{0,1\}^S$,</p><div class="math-display">$$\rho_S^{-1}(A\circ B)=\rho_S^{-1}(A)\circ\rho_S^{-1}(B).$$</div>

<h3 id="section-endpoints">Deterministic product laws</h3>
<a id="tag-E7HI" data-assertion="proposition" data-title="Disjoint-occurrence bound for finite deterministic profiles"></a><p>Suppose $I$ is finite and $q_i\in\{0,1\}$ for every coordinate. Then for arbitrary events $A,B$,</p><div class="math-display">$$\mathbb P_q(A\circ B)\leq\mathbb P_q(A)\mathbb P_q(B).$$</div>

<a id="tag-E7K6" data-assertion="proposition" data-title="Deterministic Bernoulli profiles on arbitrary coordinate sets"></a>
<p>For any coordinate set $I$ and any $u\subseteq I$, the product law with $q_i=\mathbf1_{\{i\in u\}}$ equals the Dirac law $\delta_u$ on the product sigma-algebra. Consequently every measurable event $A$ has probability $\mathbf1_A(u)$, and every integrable real observable $f$ has expectation $f(u)$. On a finite coordinate set every event and real observable is measurable and integrable; in particular the all-closed and all-open expectations are $f(\varnothing)$ and $f(I)$.</p>

## Examples and non-examples {#section-examples}

<p>For the single-coordinate event $A_i=\{\omega:i\in\omega\}$, every open witness contains $i$. Thus $A_i\circ A_i=\varnothing$, while $A_i\circ A_j=A_i\cap A_j$ for $i\ne j$, witnessed by the two singletons. Three distinct coordinates being open likewise gives three disjoint singleton witnesses.</p>
<p>On an infinite coordinate set $I$, the event $A=\{I\}$ that every coordinate is open has $A\circ\Omega=\varnothing$ for the sure event $\Omega$. Any finite set of coordinates leaves some coordinate outside it that can be closed. On a finite coordinate set, the whole set witnesses $A$ whenever it occurs, and the empty set witnesses $\Omega$, so $A\circ\Omega=A$ for every event $A$.</p>

## Idea of the proof {#section-idea}

<p>For an increasing event, keep the open coordinates of a forcing set and evaluate the event with all other coordinates closed. The resulting open witness can itself be treated as a configuration, which permits repeated disjoint occurrence to be unpacked one witness at a time. Restriction works because coordinates outside the restricted set do not affect its events.</p>

## Proof {#section-proof}

:::details Containment, symmetry and monotonicity
<p>A configuration agrees with itself on each certificate, so both events occur. Swapping the certificates proves symmetry. A certificate forcing an event also forces every larger event, which proves monotonicity.</p>
:::

:::details Open witnesses
<p>Given certificates $F,H$ at $\omega$, the configuration $F\cap\omega$ agrees with $\omega$ on $F$, so it belongs to $A$; similarly $H\cap\omega\in B$. These two open sets are finite and disjoint. Conversely, if $F\subseteq\omega$ and $F\in A$, every configuration agreeing with $\omega$ on $F$ contains $F$, hence belongs to $A$ by increasingness. The same argument applies to $H$. Finally, the same open witnesses work in every configuration containing $\omega$.</p>
:::

:::details Distribution over unions
<p>An open witness $F$ belonging to $A\cup B$ belongs to one of $A$ and $B$, so its disjoint companion for $C$ witnesses one of the events on the right. The reverse inclusion follows by monotonicity. Symmetry gives the second identity.</p>
:::

:::details Three witnesses and associativity
<p>Suppose $S$ and $K$ are disjoint open witnesses for $A\circ B$ and $C$. Applying the open-witness characterization inside the configuration $S$ gives disjoint $F,H\subseteq S$ belonging to $A,B$. They are each disjoint from $K$. Conversely, three such witnesses yield the outer witnesses $F\cup H$ and $K$: the former belongs to $A\circ B$ by its witnesses $F,H$. Grouping $H\cup K$ instead gives the same three-witness characterization for $A\circ(B\circ C)$.</p>
:::

:::details Coordinate restriction
<p>Certificates on $S$ also force the corresponding inverse-image events on $I$. Conversely, suppose $F$ certifies $\rho_S^{-1}(A)$ at $\omega$. To see that $F\cap S$ certifies $A$ at $\rho_S(\omega)$, take a configuration $\eta$ on $S$ agreeing there, and extend it to $I$ by retaining $\omega$ outside $S$. The extension agrees with $\omega$ on all of $F$, so its restriction $\eta$ belongs to $A$. Restrict the second certificate in the same way. Intersecting with $S$ preserves finiteness and disjointness.</p>
:::

:::details Deterministic finite profiles
<p>Put $u=\{i:q_i=1\}$. The product law is concentrated at $u$, so every event $C$ has probability $\mathbf1_C(u)$. The bound is therefore the indicator inequality $\mathbf1_{A\circ B}(u)\leq\mathbf1_A(u)\mathbf1_B(u)$, which follows from $A\circ B\subseteq A\cap B$.</p>
:::

:::details Dirac law for deterministic profiles
<p>On each finite-coordinate cylinder the product probability is one if its prescribed coordinates agree with $u$, and zero otherwise. This is exactly its Dirac probability. Finite cylinders form a generating intersection-stable family, so uniqueness of probability measures gives equality on the product sigma-algebra. The event and integral formulas follow.</p>
:::

## Consequences and applications {#section-applications}

<p>When two events depend on the same finite set of coordinates, restriction computes their disjoint occurrence on that finite space. If the coordinates have a <a href="/articles/product-model/">product Bernoulli law</a>, this enables the finite-coordinate <a href="/tag/BNY8/">BK inequality</a> to bound the probability of separate increasing witnesses by the product of the two event probabilities.</p>

## History and attribution {#section-history}

<p>Van den Berg and Kesten use disjoint occurrence to bound the probability of multiple connections. The finite-witness formulation used here is discussed in [@hutchcroft-book].</p>
