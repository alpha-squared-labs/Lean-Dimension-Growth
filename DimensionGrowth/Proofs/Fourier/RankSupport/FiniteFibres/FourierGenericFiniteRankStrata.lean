/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Uniform strata by geometric fibre cardinality. Distinct-point incidences
give equations for the rank strata on the quasi-finite part, independently of
the characteristic, the character, the phase coefficients and the quadratic unit. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier

private theorem all_bound (m b t : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] (S : Fin t → Set (Vec k m)),
      (∀ i, complexity (S i) b) → complexity {x | ∀ i, x ∈ S i} c := by
  induction t with
  | zero =>
    refine ⟨m+1,fun k _ S _ ↦ ?_⟩
    let U : Chart k m := ⟨[],[]⟩
    simpa [U, Chart.carrier] using
      (Chart.complexity_carrier (U := U) (b := 0) (by simp [U, Chart.bounded]))
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨b+c+b*c,fun k _ S h ↦ ?_⟩
    have eq : {x | ∀ i, x ∈ S i} = S 0 ∩ {x | ∀ i : Fin t, x ∈ S i.succ} := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [eq]
    exact (h 0).inter (hc k (fun i ↦ S i.succ) (fun _ ↦ h _))

private def rowCoordinate (p : ℕ) {n t : ℕ} (i : Fin t) (a : Fin n) :
    Fin (p+t*n) := (finProdFinEquiv (i,a)).natAdd p

private def jointCoordinate (p n t : ℕ) (i : Fin t) :
    Fin (p+n) → Fin (p+t*n) :=
  Fin.append (Fin.castAdd (t*n)) (rowCoordinate p i)

private theorem rowDistinct_bound (p n t : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] (i j : Fin t),
      complexity {x : Vec k (p+t*n) | i ≠ j → x ∘ rowCoordinate p i ≠ x ∘ rowCoordinate p j} c := by
  let m := p+t*n
  let a := m+(n+1)+1
  obtain ⟨c,neg⟩ := constructibleComplement_bound m a
  refine ⟨max (m+1) c,fun k _ i j ↦ ?_⟩
  by_cases eq : i=j
  · let U : Chart k m := ⟨[],[]⟩
    have h : complexity (Set.univ : Set (Vec k m)) (m+1) := by
      simpa [U, Chart.carrier] using
        (Chart.complexity_carrier (U := U) (b := 0) (by simp [U, Chart.bounded]))
    simpa [eq] using h.enlarge (le_max_left (m+1) c)
  · let f (l : Fin n) : Poly k m := X (rowCoordinate p i l) - X (rowCoordinate p j l)
    let U : Chart k m := ⟨List.ofFn f,[]⟩
    have bU : U.bounded (n+1) := by
      refine ⟨by simp [U],?_⟩
      intro P hP
      obtain ⟨l,rfl⟩ : ∃ l, f l=P := by simpa [U] using hP
      exact ((totalDegree_sub ..).trans (max_le (by simp) (by simp)) : (f l).totalDegree ≤ 1).trans (by omega)
    have eqU : U.carrier = {x : Vec k m | x ∘ rowCoordinate p i = x ∘ rowCoordinate p j} := by
      ext x
      simp [U, Chart.carrier, f, funext_iff, sub_eq_zero]
    have h := neg k U.carrier (Chart.complexity_carrier bU)
    rw [eqU] at h
    simpa [eq, Set.compl_ofPred] using h.enlarge (le_max_right (m+1) c)

/-- For a uniformly presented family, the locus of fibres containing at
least a prescribed number of distinct geometric points has bounded complexity. -/
theorem fibreEmbeddingLocus_bound (p n b t : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Vec k p → Set (Vec k n)),
      complexity (joint S) b → complexity {z | Nonempty (Fin t ↪ S z)} c := by
  let m := p+t*n
  obtain ⟨d,distinct⟩ := rowDistinct_bound p n t
  obtain ⟨d₁,all₁⟩ := all_bound m d t
  obtain ⟨d₂,all₂⟩ := all_bound m d₁ t
  obtain ⟨a,allA⟩ := all_bound m (m+b) t
  obtain ⟨c,proj⟩ := constructibleCoordinateImage_bound m p (a+d₂+a*d₂) (Fin.castAdd (t*n))
  refine ⟨c,fun k _ _ S cs ↦ ?_⟩
  let row (x : Vec k m) (i : Fin t) : Vec k n := x ∘ rowCoordinate p i
  let V := {x : Vec k m | ∀ i, x ∘ jointCoordinate p n t i ∈ joint S}
  let W := {x : Vec k m | ∀ i j : Fin t, i ≠ j → row x i ≠ row x j}
  have cv : complexity V a := allA k _ (fun i ↦ cs.pullCoordinates (jointCoordinate p n t i))
  have cw : complexity W d₂ := all₂ k _ (fun i ↦ all₁ k _ (fun j ↦ distinct k i j))
  have rowmem (x : Vec k m) (i : Fin t) :
      x ∘ jointCoordinate p n t i ∈ joint S ↔ row x i ∈ S (x ∘ Fin.castAdd (t*n)) := by
    simp [joint, jointCoordinate, row, Function.comp_def]
  have image : (fun x : Vec k m ↦ x ∘ Fin.castAdd (t*n)) '' (V ∩ W) =
      {z | Nonempty (Fin t ↪ S z)} := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hw⟩,rfl⟩
      exact ⟨⟨fun i ↦ ⟨row x i,(rowmem x i).mp (hx i)⟩,
        fun i j eq ↦ by_contra (fun ne ↦ hw i j ne (congrArg Subtype.val eq))⟩⟩
    · rintro ⟨e⟩
      let x : Vec k m := Fin.append z (fun a ↦ (e (finProdFinEquiv.symm a).1).val (finProdFinEquiv.symm a).2)
      have head : x ∘ Fin.castAdd (t*n) = z := by ext; simp [x]
      have rows (i : Fin t) : row x i = (e i).val := by
        ext l
        simp only [row,x,rowCoordinate,Function.comp_apply,Fin.append_right,Equiv.symm_apply_apply]
      refine ⟨x,⟨fun i ↦ (rowmem x i).mpr (by rw [head,rows]; exact (e i).property),
        fun i j ne eq ↦ ne (e.injective (Subtype.ext ?_))⟩,head⟩
      simpa only [← rows] using eq
  rw [←image]
  exact proj k _ (cv.inter cw)

private theorem embedding_iff {α : Type*} {T : Set α} (hT : T.Finite) (t : ℕ) :
    Nonempty (Fin t ↪ T) ↔ t ≤ T.ncard := by
  let := hT.fintype
  simpa [Set.ncard, Nat.card_eq_fintype_card] using
    (Function.Embedding.nonempty_iff_card_le (α := Fin t) (β := T))

private theorem infinite_embedding {α : Type*} {T : Set α} (hT : T.Infinite) (t : ℕ) :
    Nonempty (Fin t ↪ T) :=
  ⟨(Fin.valEmbedding (n := t)).trans (hT.natEmbedding T)⟩

/-- The exact finite point-count locus, including the empty-fibre locus
at zero. The two adjacent embedding conditions automatically exclude infinite fibres. -/
theorem exactFiniteFibreLocus_bound (p n b t : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Vec k p → Set (Vec k n)),
      complexity (joint S) b → complexity {z | (S z).Finite ∧ (S z).ncard = t} c := by
  obtain ⟨a,ha⟩ := fibreEmbeddingLocus_bound p n b t
  obtain ⟨d,hd⟩ := fibreEmbeddingLocus_bound p n b (t+1)
  obtain ⟨v,hv⟩ := constructibleComplement_bound p d
  refine ⟨a+v+a*v,fun k _ _ S cs ↦ ?_⟩
  have eq : {z | (S z).Finite ∧ (S z).ncard=t} =
      {z | Nonempty (Fin t ↪ S z)} ∩ {z | Nonempty (Fin (t+1) ↪ S z)}ᶜ := by
    ext z
    change _ ↔ Nonempty (Fin t ↪ S z) ∧ ¬Nonempty (Fin (t+1) ↪ S z)
    by_cases h : (S z).Finite
    · simp only [Set.mem_ofPred_eq,h,true_and,embedding_iff h]
      omega
    · exact ⟨fun hh ↦ (h hh.1).elim,fun hh ↦ (hh.2 (infinite_embedding h _)).elim⟩
  rw [eq]
  exact (ha k S cs).inter (hv k _ (hd k S cs))

/-- One complexity and cardinality budget partitions the whole parameter
space into the infinite-fibre locus and the exact finite point-count loci.
Both bounds are chosen before the field and the defining coefficients. -/
theorem fibreCardinalityStrata_bound (p n b : ℕ) :
    ∃ D c, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Vec k p → Set (Vec k n)),
      complexity (joint S) b →
      complexity {z | (S z).Infinite} c ∧
      (∀ t ≤ D, complexity {z | (S z).Finite ∧ (S z).ncard=t} c) ∧
      ∀ z, (S z).Finite → (S z).ncard ≤ D := by
  classical
  obtain ⟨L,_,card⟩ := finiteConstructible_card b n
  let D := ⌈L⌉₊
  choose B bound using exactFiniteFibreLocus_bound p n b
  obtain ⟨a,ha⟩ := fibreEmbeddingLocus_bound p n b (D+1)
  let c := max a ((Finset.range (D+1)).sup B)
  refine ⟨D,c,fun k _ _ S cs ↦ ?_⟩
  have lim (z) (finite : (S z).Finite) : (S z).ncard ≤ D := by
    have eq : {x : Vec k n | Fin.append z x ∈ joint S} = S z := by
      ext x
      simp [joint]
    have cx : complexity (S z) b := eq ▸ cs.fibre z
    exact Nat.cast_le.mp ((card k _ cx finite).2.trans (Nat.le_ceil L))
  have eq : {z | (S z).Infinite} = {z | Nonempty (Fin (D+1) ↪ S z)} := by
    ext z
    refine ⟨fun h ↦ infinite_embedding h _,fun h fin ↦ ?_⟩
    exact (Nat.not_succ_le_self D) (((embedding_iff fin _).mp h).trans (lim z fin))
  exact ⟨eq ▸ (ha k S cs).enlarge (le_max_left ..), fun t ht ↦ (bound t k S cs).enlarge
    ((Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans (le_max_right ..)),lim⟩

/-- On each finite cardinality stratum all the compact geometric ranks of
the prescribed realization are determined, for arbitrary additive characters
and quadratic units. The infinite-fibre complement has the same uniform budget. -/
theorem geometricRanks_finiteStrata (base : EtaleData) (ι : Coeff →+* ℂ) (p n b : ℕ) :
    ∃ D c, ∀ (k : Type) [Field k] [Fintype k] (A : Phase k p n), ringChar k ≠ 2 → A.bounded b →
      complexity {z | (A.domain z).Infinite} c ∧
      (∀ t ≤ D, complexity {z | (A.domain z).Finite ∧ (A.domain z).ncard=t} c) ∧
      ∀ z, (A.domain z).Finite → (A.domain z).ncard ≤ D ∧ ∀ (ψ : AddChar k ℂ) i,
        (base.withGeometricRanks ι).rank A ψ z i = if i=0 then (A.domain z).ncard else 0 := by
  obtain ⟨D,c,uniform⟩ := fibreCardinalityStrata_bound p n b
  refine ⟨D,c,fun k _ _ A odd size ↦ ?_⟩
  obtain ⟨ci,exactCard,cap⟩ := uniform (Alg k) A.domain size.1
  refine ⟨ci,exactCard,fun z finite ↦ ⟨cap z finite,fun ψ i ↦ ?_⟩⟩
  cases i with
  | zero => simpa using geometricRanks_finiteFibre_zero base ι A size z finite odd ψ
  | succ i => simpa using geometricRanks_finiteFibre_positive base ι A size z finite odd ψ i

/-- A single budget in the quantifier order of FOURIER, including both
ambient arities. The exact-count strata are pairwise disjoint by definition. -/
theorem geometricRanks_uniformFiniteStrata (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      ringChar k ≠ 2 → A.bounded b → ∃ D ≤ c,
      complexity {z | (A.domain z).Infinite} c ∧
      (∀ t ≤ D, complexity {z | (A.domain z).Finite ∧ (A.domain z).ncard=t} c) ∧
      ∀ z, (A.domain z).Finite → (A.domain z).ncard ≤ D ∧ ∀ (ψ : AddChar k ℂ) i,
        (base.withGeometricRanks ι).rank A ψ z i = if i=0 then (A.domain z).ncard else 0 := by
  classical
  choose D C strat using fun j : Fin (b+1) × Fin (b+1) ↦
    geometricRanks_finiteStrata base ι j.1.val j.2.val b
  let budget j := max (D j) (C j)
  refine ⟨Finset.univ.sup budget,fun k _ _ p n A odd size ↦ ?_⟩
  have arities := size.1.1
  let j : Fin (b+1) × Fin (b+1) := (⟨p,by omega⟩,⟨n,by omega⟩)
  obtain ⟨infinite,exactCard,ranks⟩ := strat j k A odd size
  have bound : budget j ≤ Finset.univ.sup budget := Finset.le_sup (Finset.mem_univ j)
  have c := (le_max_right (D j) (C j)).trans bound
  exact ⟨D j,(le_max_left ..).trans bound,infinite.enlarge c,
    fun t ht ↦ (exactCard t ht).enlarge c,ranks⟩

end DimensionGrowth.Fourier
