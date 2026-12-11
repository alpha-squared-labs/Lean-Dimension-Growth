/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FiniteFieldGenericHyperplaneDegree
import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform specialization of a geometrically integral generic hyperplane
section. A universal finite test list in the coefficients of the input
polynomial and the hyperplane parameters supplies a single polynomial of
bounded degree. One rational pencil avoids it except at boundedly many
intercepts. Only the geometric assertion over the algebraically closed
function field is required by this argument. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Qualitative Bertini input for affine hypersurfaces of dimension n+1.
The parameter field is algebraically closed, including over finite fields
of small characteristic. -/
def finiteFieldGenericHyperplane (n δ : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (F : Poly k ((n+1)+1)), F.totalDegree = δ →
    Irreducible (geometric F) → ¬hasLinearDirection F → (∀ p, ¬pointOrderAtLeast F p (δ-1)) →
    Irreducible (genericHyperplaneSlice F)

/-- This specialization estimate depends only on the number of variables
and the degree. The input that the generic slice is integral is needed
only for the particular polynomial being specialized. -/
theorem finiteFieldGenericHyperplane_test (r δ : ℕ) (degree : 1 ≤ δ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] (F : Poly k (r+1)), F.totalDegree ≤ δ →
      (genericHyperplaneSlice F).totalDegree = δ → Irreducible (genericHyperplaneSlice F) →
      ∃ P : Poly k (r+1), P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ z : Vec k (r+1), eval z P ≠ 0 →
        (parallelHyperplaneSlice (Fin.tail z) (z 0) F).totalDegree = δ ∧
        Irreducible (geometric (parallelHyperplaneSlice (Fin.tail z) (z 0) F)) := by
  classical
  let I := AffineTerms (r+1) δ ⊕ Fin (r+1)
  let R := MvPolynomial I ℤ
  let U := affineFromCoefficients (fun i : AffineTerms (r+1) δ ↦ (X (.inl i) : R))
  let V := parallelHyperplaneSlice (fun i : Fin r ↦ (X (.inr i.succ) : R)) (X (.inr 0)) U
  obtain ⟨H,transfer⟩ := affineIrreducibility_tests V δ degree
  refine ⟨∑ f ∈ H,f.totalDegree,?_⟩
  intro k _ F fd full irr
  let S := Poly k (r+1)
  let vals : I → S := Sum.elim (fun i ↦ C (F.coeff i.val)) X
  let γ := (C : k →+* S).comp (Int.castRingHom k)
  let φ : R →+* S := eval₂Hom γ vals
  have vars (i : I) : φ (X i) = vals i := eval₂Hom_X' ..
  have orig : map φ U = map (C : k →+* S) F := by
    have recover := congrArg (map (C : k →+* S)) (affineFromCoefficients_recover F fd)
    rw [map_affineFromCoefficients] at recover
    rw [show U = _ from rfl,map_affineFromCoefficients,←recover]
    exact congrArg affineFromCoefficients (funext fun i ↦ vars (.inl i))
  have family : map φ V = parallelHyperplaneSlice (fun i : Fin r ↦ X i.succ) (X 0) (map (C : k →+* S) F) := by
    change map φ (parallelHyperplaneSlice _ _ U) = _
    rw [parallelHyperplaneSlice_map,orig,vars]
    exact congrArg (fun w ↦ parallelHyperplaneSlice w (X 0) (map (C : k →+* S) F))
      (funext fun i ↦ vars (.inr i.succ))
  have model {l : Type} [Field l] (θ : S →+* l) : map (θ.comp φ) V =
      parallelHyperplaneSlice (fun i : Fin r ↦ θ (X i.succ)) (θ (X 0)) (map (θ.comp C) F) := by
    rw [←map_map,family,parallelHyperplaneSlice_map,map_map]
    rfl
  let ι := genericHyperplaneMap k r
  have inj : Function.Injective ι := (algebraMap (FractionRing S) (Alg (FractionRing S))).injective.comp
    (IsFractionRing.injective S (FractionRing S))
  have generic : map (ι.comp φ) V = genericHyperplaneSlice F := model ι
  let T := H.filter fun f ↦ φ f ≠ 0
  let P := ∏ f ∈ T,φ f
  have nonzero : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf ↦ (Finset.mem_filter.mp hf).2)
  have small (f : R) : (φ f).totalDegree ≤ f.totalDegree := by
    exact (totalDegree_eval₂_C_comp_le f (Int.castRingHom k) (f:=vals) (D:=1) (fun i _ ↦ by
      cases i with
      | inl j => change (C (F.coeff j.val) : S).totalDegree ≤ 1; simp
      | inr j => exact TauCeti.totalDegree_X_le j)).trans_eq (Nat.mul_one _)
  have cap : P.totalDegree ≤ ∑ f ∈ H,f.totalDegree := (totalDegree_finsetProd T (fun f ↦ φ f)).trans
    ((Finset.sum_le_sum fun f _ ↦ small f).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)))
  refine ⟨P,nonzero,cap,?_⟩
  intro z nz
  let j := algebraMap k (Alg k)
  let θ := j.comp (eval z)
  have agree (f) (hf : f ∈ H) : (ι.comp φ) f=0 ↔ (θ.comp φ) f=0 := by
    by_cases zero : φ f=0
    · simp [zero]
    have val : eval z (φ f) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff.mp (show (∏ g ∈ T,eval z (φ g)) ≠ 0 by simpa only [P,map_prod] using nz))
      exact Finset.mem_filter.mpr ⟨hf,zero⟩
    simp only [RingHom.comp_apply,map_eq_zero_iff ι inj,map_eq_zero_iff j j.injective,θ,zero,val]
  obtain ⟨d,i⟩ := transfer _ _ (ι.comp φ) (θ.comp φ) agree (generic ▸ full) (generic ▸ irr)
  let A := parallelHyperplaneSlice (Fin.tail z) (z 0) F
  have spec : map (θ.comp φ) V = geometric A := by
    rw [model]
    change _ = map j (parallelHyperplaneSlice (Fin.tail z) (z 0) F)
    rw [parallelHyperplaneSlice_map]
    have cn : θ.comp (C : k →+* S) = j := by
      ext a
      change j (eval z (C a)) = j a
      rw [eval_C]
    have coordinate (i : Fin (r+1)) : θ (X i) = j (z i) := congrArg j (eval_X (f:=z) i)
    rw [cn,coordinate]
    exact congrArg (fun w ↦ parallelHyperplaneSlice w (j (z 0)) (map j F)) (funext fun i ↦ coordinate i.succ)
  refine ⟨?_,spec ▸ i⟩
  rw [spec] at d
  simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using d

/-- A polynomial of degree D in slope and intercept admits a rational slope
for which at most D intercepts are excluded, provided q>D. -/
theorem finiteFieldPencil_avoid {k : Type} [Field k] [Fintype k] {n D : ℕ}
    (P : Poly k ((n+1)+1)) (nz : P ≠ 0) (pd : P.totalDegree ≤ D) (large : D < Fintype.card k) :
    ∃ (w : Vec k (n+1)) (bad : Finset k), bad.card ≤ D ∧ ∀ t ∉ bad, eval (Fin.cons t w) P ≠ 0 := by
  classical
  let L := finSuccEquiv k (n+1) P
  have nl : L ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv k (n+1)).injective).mpr nz
  let A := L.leadingCoeff
  have na : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr nl
  have ad : A.totalDegree ≤ D := (Nat.le_add_right ..).trans
    ((totalDegree_coeff_finSuccEquiv_add_le P L.natDegree na).trans pd)
  obtain ⟨w,nw⟩ : ∃ w : Vec k (n+1), eval w A ≠ 0 := by
    by_contra! all
    have univ : {x | eval x A = 0} = Set.univ := Set.eq_univ_of_forall all
    have card := finiteFieldPolynomial_zeroCard A na
    rw [univ,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,pow_succ] at card
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (ad.trans_lt large) (pow_pos Fintype.card_pos n)))
      (by simpa only [mul_comm (Fintype.card k ^ n)] using card)
  let B := L.map (eval w)
  have nb : B ≠ 0 := by
    intro z
    apply nw
    change eval w (L.coeff L.natDegree)=0
    rw [←Polynomial.coeff_map,show L.map (eval w)=0 from z,Polynomial.coeff_zero]
  refine ⟨w,B.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' B).trans
    ((Polynomial.natDegree_map_le ..).trans ((natDegree_finSuccEquiv P).le.trans ((degreeOf_le_totalDegree P 0).trans pd)))),?_⟩
  intro t avoid zero
  apply avoid
  apply Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nb).mpr ?_)
  change Polynomial.eval t (Polynomial.map (eval w) (finSuccEquiv k (n+1) P)) = 0
  rwa [←eval_eq_eval_mv_eval']

/-- The qualitative generic section statement alone supplies a pencil
defined over the original finite field, uniformly in its characteristic. -/
theorem finiteFieldParallelPencils_of_generic (n δ : ℕ) (degree : 1 ≤ δ)
    (bertini : finiteFieldGenericHyperplane n δ) : finiteFieldParallelPencils n δ := by
  obtain ⟨D,test⟩ := finiteFieldGenericHyperplane_test (n+1) δ degree
  refine ⟨D,(D+1:ℕ),by exact_mod_cast (show 1 ≤ D+1 by omega),?_⟩
  intro k _ _ large F deg irr linear centre
  obtain ⟨P,np,dp,good⟩ := test k F deg.le ((genericHyperplaneSlice_totalDegree F).trans deg)
    (bertini k F deg irr linear centre)
  obtain ⟨w,bad,num,avoid⟩ := finiteFieldPencil_avoid P np dp (by exact_mod_cast large)
  exact ⟨w,bad,num,fun t ht ↦ by simpa using good (Fin.cons t w) (avoid t ht)⟩

/-- A one-dimensional point estimate and qualitative generic hyperplane
integrality supply the general finite-field input. Plane quadrics and
plane cubics have their own reductions, so the additional curve input
starts in degree four. -/
theorem finiteFieldHypersurfaceCount_of_planeCubicAndBertini (plane : finiteFieldSmoothProjectivePlaneCubicCount)
    (curves : ∀ δ : ℕ, 4 ≤ δ → finiteFieldCountWithoutCentre 1 δ)
    (sections : ∀ n δ : ℕ, 1 ≤ n → 3 ≤ δ → finiteFieldGenericHyperplane n δ) :
    Claim.finiteFieldHypersurfaceCount := by
  intro n δ dim degree
  rcases eq_or_lt_of_le degree with rfl | higher
  · exact finiteFieldQuadric_source n dim
  have all : ∀ r : ℕ, finiteFieldHypersurfaceCountAt r δ := by
    intro r
    induction r with
    | zero => exact finiteFieldZeroDimensional_count δ (by omega)
    | succ r ih =>
      cases r with
      | zero =>
        by_cases cubic : δ=3
        · subst δ
          change finiteFieldHypersurfaceCountAt 1 3
          simpa only [finiteFieldHypersurfaceCountAt,Nat.cast_one] using
            finiteFieldPlaneCubic_source_of_projectivelySmooth plane
        · exact finiteFieldCountAt_of_projectionCases 0 δ (by omega) ih (curves δ (by omega))
      | succ r =>
        exact finiteFieldCountAt_of_parallelPencils (r+1) δ (by omega) ih
          (finiteFieldParallelPencils_of_generic (r+1) δ (by omega) (sections (r+1) δ (by omega) higher))
  exact all n

/-- A Hasse trace input supplies the cubic base of the same induction. -/
theorem finiteFieldHypersurfaceCount_of_planeAndBertini (hasse : weierstrassTraceBound)
    (curves : ∀ δ : ℕ, 4 ≤ δ → finiteFieldCountWithoutCentre 1 δ)
    (sections : ∀ n δ : ℕ, 1 ≤ n → 3 ≤ δ → finiteFieldGenericHyperplane n δ) :
    Claim.finiteFieldHypersurfaceCount :=
  finiteFieldHypersurfaceCount_of_planeCubicAndBertini (finiteField_planeCubic_of_Weierstrass hasse) curves sections

end DimensionGrowth
