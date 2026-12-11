/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverIntegralModel
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.AuxiliaryEvaluationRank
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxRepresentatives

/-! Degree-t homogeneous evaluation at integral representatives in the first
projective chart. Every row uses the original numerator coordinates, including
the scaling of its degree-t evaluation. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Matrix
open scoped Classical BigOperators
namespace DimensionGrowth

/-- The same integral representative has bounded content and balanced
coordinate widths, with one constant independent of the dimension. -/
theorem projectiveCover_pointModel (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1:ℝ), ∀ {n : ℕ} (p : Point K n), ∃ x : Vec (𝓞 K) n,
      (∃ a : K, a ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x = a • p.rep) ∧
      (∀ i, integralWidth (x i : K) (A*p.mulHeight)) ∧
      ((Ideal.span (Set.range x)).absNorm:ℝ) ≤ A := by
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  obtain ⟨D,one,normalize⟩ := integralRepresentative_boundedContent K
  let M := max 1 c
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨D*M,one_le_mul_of_one_le_of_one_le one hM,?_⟩
  intro n p
  obtain ⟨b,nb,box⟩ := balance n p
  let z (i : Fin n) : 𝓞 K := ⟨(b • p.rep) i,box.1 i⟩
  have nz : z ≠ 0 := by
    intro eq
    apply smul_ne_zero nb p.rep_ne_zero
    exact congrArg (fun w : Vec (𝓞 K) n ↦ (algebraMap (𝓞 K) K) ∘ w) eq
  obtain ⟨a,x,na,coord,size,content⟩ := normalize z nz
  refine ⟨x,⟨a*b,mul_ne_zero na nb,?_⟩,?_,content.trans
    (le_mul_of_one_le_right (zero_le_one.trans one) hM)⟩
  · rw [mul_smul]
    exact funext coord
  · intro i
    refine ⟨(x i).property,fun v ↦ ?_⟩
    rw [coord,map_mul,mul_pow,mul_assoc]
    exact mul_le_mul (size v) ((box.2 i v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) p.mulHeight_pos.le))
      (pow_nonneg (apply_nonneg ..) _) (zero_le_one.trans one)

/-- Homogeneous monomials in the coordinate order X₀, X₁, …, Xₙ.
The index records the exponents beyond the first coordinate. -/
def projectiveChartEntry {R : Type} [CommRing R] {n t : ℕ}
    (x : Vec R (n+1)) (d : AffineTerms n t) : R :=
  x 0^(t-d.val.degree) * eval (Fin.tail x) (monomial d.val 1)

def projectiveChartEvaluation {R : Type} [CommRing R] {n m : ℕ}
    (x : Fin m → Vec R (n+1)) (t : ℕ) : Matrix (Fin m) (AffineTerms n t) R :=
  of fun i d ↦ projectiveChartEntry (x i) d

def firstChartCoordinates {k : Type} [Field k] {n : ℕ} (x : Vec k (n+1)) : Vec k n :=
  Fin.tail ((x 0)⁻¹ • x)

theorem firstChartCoordinates_rep {k : Type} [Field k] {n : ℕ} (x : Vec k (n+1))
    (nonzero : x 0 ≠ 0) : x = x 0 • Fin.cons 1 (firstChartCoordinates x) := by
  have first : ((x 0)⁻¹ • x) 0 = 1 := inv_mul_cancel₀ nonzero
  rw [firstChartCoordinates,← first,Fin.cons_self_tail,smul_smul,mul_inv_cancel₀ nonzero,one_smul]

theorem firstChartCoordinates_smul {k : Type} [Field k] {n : ℕ} (a : k) (nz : a ≠ 0)
    (x : Vec k (n+1)) : firstChartCoordinates (a • x) = firstChartCoordinates x := by
  change Fin.tail ((a*x 0)⁻¹ • (a • x)) = _
  rw [_root_.mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  rfl

theorem projectiveChartEntry_scale {k : Type} [Field k] {n t : ℕ}
    (x : Vec k (n+1)) (nz : x 0 ≠ 0) (d : AffineTerms n t) :
    projectiveChartEntry x d = x 0^t * eval (firstChartCoordinates x) (monomial d.val 1) := by
  have hom : (monomial d.val (1:k)).IsHomogeneous d.val.degree := isHomogeneous_monomial 1 rfl
  have tail : Fin.tail x = x 0 • firstChartCoordinates x := congrArg Fin.tail (firstChartCoordinates_rep x nz)
  rw [projectiveChartEntry,tail,hom.eval_smul,← mul_assoc,← pow_add,Nat.sub_add_cancel
    (Nat.le_of_lt_succ (mem_jetExponents.mp d.property))]

theorem map_projectiveChartEntry {R S : Type} [CommRing R] [CommRing S] {n t : ℕ}
    (φ : R →+* S) (x : Vec R (n+1)) (d : AffineTerms n t) :
    φ (projectiveChartEntry x d) = projectiveChartEntry (φ ∘ x) d := by
  simp only [projectiveChartEntry,map_mul,map_pow,map_eval,map_monomial,map_one]
  rfl

/-- The nonzero coordinate may vary in size from row to row. Each
integral m-by-m minor gains exactly the product of the m row scalars. -/
theorem projectiveChart_minorScale {K : Type} [Field K] [NumberField K] {n m t : ℕ}
    (x : Fin m → Vec (𝓞 K) (n+1)) (nz : ∀ i, x i 0 ≠ 0) (c : Fin m → AffineTerms n t) :
    let φ := algebraMap (𝓞 K) K
    φ (rowMinor (projectiveChartEvaluation x t) c) =
      (∏ i, (φ (x i 0))^t) *
      rowMinor (affineEvaluationMatrix (fun i ↦ firstChartCoordinates (φ ∘ x i)) t) c := by
  intro φ
  let M := (affineEvaluationMatrix (fun i ↦ firstChartCoordinates (φ ∘ x i)) t).submatrix id c
  let a (i : Fin m) := (φ (x i 0))^t
  have eq : ((projectiveChartEvaluation x t).submatrix id c).map φ =
      of (fun i j ↦ a i*M i j) := by
    ext i j
    change φ (projectiveChartEntry (x i) (c j)) = _
    rw [map_projectiveChartEntry,projectiveChartEntry_scale _ ((map_ne_zero_iff φ
      RingOfIntegers.coe_injective).mpr (nz i))]
    rfl
  rw [rowMinor,RingHom.map_det]
  change (((projectiveChartEvaluation x t).submatrix id c).map φ).det = (∏ i, a i)*M.det
  rw [eq]
  exact Matrix.det_mul_column a M

/-- A failure of the chart rank gives a degree-t form on the chart. The
first coordinate covers its complement at the cost of one further degree. -/
theorem projectiveChart_relationCover {K : Type} [Field K] [NumberField K] {n δ t : ℕ}
    (F : Poly K (n+1)) (form : geoForm δ F) (hδ : 2 ≤ δ) (T : ℝ)
    (G : Poly K n) (dg : G.totalDegree ≤ t) (proper : ¬ geometric (firstChart 1 F) ∣ geometric G)
    (vanish : ∀ p ∈ atHeight {q ∈ hypersurface F | q.rep ∉ singularCone F} T, p.rep 0 ≠ 0 →
      eval (firstChartCoordinates p.rep) G = 0) :
    smoothProjectiveCovering F T (t+1:ℕ) := by
  let H := homogenized G t
  have hom : H.IsHomogeneous t := homogenized_homogeneous ..
  have recover : firstChart 1 H = G := MvPolynomial.funext fun y ↦
    (firstChart_eval ..).trans (homogenized_atOne G dg y)
  have notH : ¬ F ∣ H := fun dvd ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K)))
    (recover ▸ map_dvd (firstChart (1:K)) dvd))
  have notX : ¬ F ∣ X (0:Fin (n+1)) := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd (X_ne_zero _)
    rw [form.1.totalDegree form.irreducible.ne_zero,totalDegree_X] at le
    omega
  refine ⟨t+1,H*X 0,le_rfl,hom.mul (isHomogeneous_X _ _),fun dv ↦
    (form.irreducible.prime.dvd_or_dvd dv).elim notH notX,?_⟩
  intro p hp
  change eval p.rep (H*X 0) = 0
  rw [map_mul,eval_X]
  by_cases nz : p.rep 0 = 0
  · simp [nz]
  have h : eval p.rep H = 0 := calc
    _ = eval (p.rep 0 • Fin.cons 1 (firstChartCoordinates p.rep)) H :=
      congrArg (fun x ↦ eval x H) (firstChartCoordinates_rep _ nz)
    _ = 0 := by rw [hom.eval_smul,homogenized_atOne G dg,vanish p hp nz,mul_zero]
  rw [h,zero_mul]

/-- Original distinct smooth height-bounded points in the first chart, with
their balanced integral representatives and the norms of their coordinate
ideals. -/
structure ProjectiveCoverFrame {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K (n+1)) (T A : ℝ) (m : ℕ) where
  points : Fin m ↪ {p : Point K (n+1) // p ∈
    atHeight {q ∈ hypersurface F | q.rep ∉ singularCone F} T ∧ p.rep 0 ≠ 0}
  x : Fin m → Vec (𝓞 K) (n+1)
  lifts : ∀ i, ∃ a : K, a ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x i = a • (points i).val.rep
  width : ∀ i j, integralWidth (x i j : K) (A*T)
  content : ∀ i, ((Ideal.span (Set.range (x i))).absNorm:ℝ) ≤ A

theorem ProjectiveCoverFrame.first_ne_zero {K : Type} [Field K] [NumberField K] {n m : ℕ}
    {F : Poly K (n+1)} {T A : ℝ} (rows : ProjectiveCoverFrame F T A m) (i : Fin m) :
    rows.x i 0 ≠ 0 := by
  obtain ⟨a,na,eq⟩ := rows.lifts i
  exact fun z ↦ mul_ne_zero na (rows.points i).property.2
    ((congrFun eq 0).symm.trans ((congrArg (algebraMap (𝓞 K) K) z).trans (map_zero _)))

theorem ProjectiveCoverFrame.on_chart {K : Type} [Field K] [NumberField K] {n m : ℕ}
    {F : Poly K (n+1)} {T A : ℝ} (rows : ProjectiveCoverFrame F T A m)
    (i : Fin m) (hom : F.IsHomogeneous δ) :
    eval (firstChartCoordinates ((algebraMap (𝓞 K) K) ∘ rows.x i)) (firstChart 1 F) = 0 := by
  obtain ⟨a,na,eq⟩ := rows.lifts i
  rw [eq,firstChartCoordinates_smul a na,firstChart_eval]
  let p := (rows.points i).val
  have nz := (rows.points i).property.2
  have van : eval p.rep F = 0 := (rows.points i).property.1.1.1
  have same := congrArg (fun x ↦ eval x F) (firstChartCoordinates_rep p.rep nz)
  rw [van,hom.eval_smul] at same
  exact (mul_eq_zero.mp same.symm).resolve_left (pow_ne_zero _ nz)

/-- The exact Hilbert rank in projective dimension n−1. Failure of
coverage selects original distinct rows, and a nonzero integral minor in
all degree-t homogeneous monomials, at any t ≥ δ. -/
theorem projectiveCover_or_hilbertMinor (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1:ℝ), ∀ {n δ t : ℕ} (F : Poly K (n+1)) (T : ℝ),
      geoForm δ F → 2 ≤ δ → δ ≤ t →
      let m := (t+n).choose n - (t-δ+n).choose n
      smoothProjectiveCovering F T (t+1:ℕ) ∨
      ∃ rows : ProjectiveCoverFrame F T A m,
        rowMinorIdeal (projectiveChartEvaluation rows.x t) ≠ ⊥ := by
  obtain ⟨A,one,model⟩ := projectiveCover_pointModel K
  refine ⟨A,one,?_⟩
  intro n δ t F T form hδ ht m
  let S := {p : Point K (n+1) | p ∈ atHeight {q ∈ hypersurface F | q.rep ∉ singularCone F} T ∧ p.rep 0 ≠ 0}
  have : Finite S := ((atHeight_finite _ _).subset (fun _ h ↦ h.1 : S ⊆ _)).to_subtype
  choose x lift width content using fun p : S ↦ model p.val
  let u (p : S) := firstChartCoordinates p.val.rep
  rcases affineEquation_or_evaluationMinor (firstChart 1 F)
    (firstChart_degree_of_irreducible form.1 form.irreducible hδ) ht u with
    ⟨G,dg,proper,van⟩ | ⟨select,c,nz⟩
  · exact Or.inl (projectiveChart_relationCover F form hδ T G dg proper (fun p hp np ↦ van ⟨p,hp,np⟩))
  · let rows : ProjectiveCoverFrame F T A m := ⟨select,x ∘ select,fun i ↦ lift _,
          fun i j ↦ ⟨(x _ j).property,fun v ↦ ((width _ j).2 v).trans
            (mul_le_mul_of_nonneg_left (select i).property.1.2 (zero_le_one.trans one))⟩,
          fun i ↦ content _⟩
    let φ := algebraMap (𝓞 K) K
    have coords (i : Fin m) : firstChartCoordinates (φ ∘ rows.x i) = u (select i) := by
      obtain ⟨a,na,eq⟩ := rows.lifts i
      rw [eq,firstChartCoordinates_smul _ na]
    have minor := projectiveChart_minorScale rows.x rows.first_ne_zero c
    change φ (rowMinor (projectiveChartEvaluation rows.x t) c) =
      (∏ i, φ (rows.x i 0)^t)*rowMinor
        (affineEvaluationMatrix (fun i ↦ firstChartCoordinates (φ ∘ rows.x i)) t) c at minor
    rw [funext coords] at minor
    have nonzero : rowMinor (projectiveChartEvaluation rows.x t) c ≠ 0 := fun z ↦
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _
        ((map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (rows.first_ne_zero i))) nz
        (minor.symm.trans ((congrArg φ z).trans (map_zero _)))
    refine Or.inr ⟨rows,fun zero ↦ nonzero ?_⟩
    have mem : rowMinor (projectiveChartEvaluation rows.x t) c ∈
        rowMinorIdeal (projectiveChartEvaluation rows.x t) := Ideal.subset_span (Set.mem_range_self _)
    simpa [zero] using mem

/-- Vanishing of the original degree-t maximal minors for one admissible t.
The frame constant is fixed before the equation and T. -/
def integralProjectiveMinorVanishing : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∀ A ≥ (1:ℝ), ∃ C : ℝ,
    ∀ (Q : Poly (𝓞 K) (e+2)) (T : ℝ), let f := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric f) → 2 ≤ T → largeCoefficients f (T^E) →
      ((affineCoefficientIdeal Q).absNorm:ℝ) ≤ D →
      ∃ t ≥ δ, (t+1:ℕ) ≤ C*projectiveCoverCost e δ T (coeffHeight f) ∧
        let n := e+1
        let m := (t+n).choose n - (t-δ+n).choose n
        ∀ rows : ProjectiveCoverFrame f T A m, rowMinorIdeal (projectiveChartEvaluation rows.x t) = ⊥

theorem projectiveCover_of_minorVanishing (minor : integralProjectiveMinorVanishing) :
    Claim.globalProjectiveCover := by
  apply projectiveCover_of_integralSmooth
  intro K _ _ e δ he hδ E hE D hD
  obtain ⟨A,hA,alternative⟩ := projectiveCover_or_hilbertMinor K
  obtain ⟨C,vanish⟩ := minor K e δ he hδ E hE D hD A hA
  refine ⟨C,?_⟩
  intro Q T f hom irr hT width content
  obtain ⟨t,ht,cost,all⟩ := vanish Q T hom irr hT width content
  rcases alternative f T ⟨hom.map _,irr⟩ hδ ht with ⟨m,G,size,rest⟩ | ⟨rows,non⟩
  · exact ⟨m,G,size.trans cost,rest⟩
  · exact (non (all rows)).elim

end DimensionGrowth
