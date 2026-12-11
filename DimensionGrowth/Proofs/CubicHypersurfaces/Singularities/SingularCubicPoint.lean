/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.FieldTheory.Galois.Infinite

/-! The singular point of an absolutely irreducible affine plane cubic descends
over every perfect field. Its coordinates have polynomial height in the
equation, uniformly over each fixed number field (the ruled affine cubic estimate). -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Slots for the binary exponents with both entries at most three.
The unused slots of a polynomial of total degree three are zero. -/
def binaryCubicExponent (i : Fin 16) : Fin 2 →₀ ℕ :=
  let j : Fin 4 × Fin 4 := finProdFinEquiv.symm i
  Finsupp.equivFunOnFinite.symm ![j.1.val,j.2.val]

theorem binaryCubicExponent_injective : Function.Injective binaryCubicExponent := by
  intro i j h
  apply (finProdFinEquiv (m := 4) (n := 4)).symm.injective
  exact Prod.ext (Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h))
    (Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h))

theorem binaryCubicExponent_covers {R : Type*} [CommSemiring R] {f : Poly R 2}
    (deg : f.totalDegree ≤ 3) {e : Fin 2 →₀ ℕ} (he : e ∈ f.support) :
    ∃ j, binaryCubicExponent j = e := by
  have h (i) : e i < 4 := Nat.lt_succ_of_le
    ((le_degreeOf_of_mem_support i he).trans ((degreeOf_le_totalDegree f i).trans deg))
  refine ⟨finProdFinEquiv (⟨e 0,h 0⟩,⟨e 1,h 1⟩),?_⟩
  ext i
  fin_cases i <;> simp [binaryCubicExponent]

def binaryCubicCoefficients {R : Type*} [CommSemiring R] (f : Poly R 2) : Vec R 16 :=
  fun i ↦ f.coeff (binaryCubicExponent i)

def binaryCubicFamily : Poly (Poly ℤ 16) 2 :=
  ∑ i, monomial (binaryCubicExponent i) (X i)

theorem binaryCubicFamily_specialize (f : Poly k 2) (deg : f.totalDegree ≤ 3) :
    MvPolynomial.map (eval₂Hom (Int.castRingHom k) (binaryCubicCoefficients f)) binaryCubicFamily = f := by
  classical
  ext e
  simp only [binaryCubicFamily,map_sum,map_monomial,coeff_sum,coeff_monomial]
  by_cases hit : ∃ i, binaryCubicExponent i = e
  · obtain ⟨i,rfl⟩ := hit
    simp [binaryCubicExponent_injective.eq_iff,binaryCubicCoefficients]
  · rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (fun h ↦ hit ⟨i,h⟩))]
    exact (notMem_support_iff.mp (fun he ↦ hit (binaryCubicExponent_covers deg he))).symm

/-- Write a polynomial over the integer parameter ring as one equation
in the parameter and fibre coordinates. -/
def incidenceEquation {p n : ℕ} : Poly (Poly ℤ p) n →+* Poly ℤ (p+n) :=
  eval₂Hom (rename (Fin.castAdd n)).toRingHom (fun i ↦ X (i.natAdd p))

theorem incidenceEquation_eval {p n : ℕ} (t : Vec k p) (z : Vec k n) (P : Poly (Poly ℤ p) n) :
    eval₂ (Int.castRingHom k) (Fin.append t z) (incidenceEquation P) =
      eval z (MvPolynomial.map (eval₂Hom (Int.castRingHom k) t) P) := by
  let ψ := eval₂Hom (Int.castRingHom k) (Fin.append t z)
  let φ := eval₂Hom (Int.castRingHom k) t
  have h : ψ.comp incidenceEquation = (eval z).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,incidenceEquation,eval₂Hom_C,map_C,eval_C]
      have r : ψ.comp (rename (Fin.castAdd n)).toRingHom = φ := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [ψ,φ]
        intro j
        change ψ (rename _ (X j)) = φ (X j)
        simp [ψ,φ]
      exact DFunLike.congr_fun r a
    · intro j
      simp [ψ,φ,incidenceEquation,Fin.append_right]
  exact DFunLike.congr_fun h P

private def singularEquations : List (Poly ℤ (16+2)) :=
  incidenceEquation binaryCubicFamily ::
    List.ofFn (fun i : Fin 2 ↦ incidenceEquation (pderiv i binaryCubicFamily))

private theorem singularEquations_fibre (f : Poly k 2) (deg : f.totalDegree ≤ 3) :
    incidenceFibre singularEquations [] (binaryCubicCoefficients f) = singularCone f := by
  ext z
  simp only [incidenceFibre,singularEquations,Set.mem_ofPred_eq,List.mem_cons,List.mem_ofFn,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · intro h
    refine ⟨?_,fun i ↦ ?_⟩
    · simpa only [incidenceEquation_eval,binaryCubicFamily_specialize f deg] using h _ (Or.inl rfl)
    · simpa only [incidenceEquation_eval,← pderiv_map,binaryCubicFamily_specialize f deg] using h _ (Or.inr ⟨i,rfl⟩)
  · intro hz P hP
    rcases hP with rfl | ⟨i,rfl⟩
    · simpa only [incidenceEquation_eval,binaryCubicFamily_specialize f deg] using hz.1
    · simpa only [incidenceEquation_eval,← pderiv_map,binaryCubicFamily_specialize f deg] using hz.2 i

theorem singularPlaneCubic_descends [PerfectField k] (f : Poly k 2) (deg : f.totalDegree = 3)
    (irr : Irreducible (geometric f)) (nonempty : (singularCone (geometric f)).Nonempty) :
    ∃ v ∈ singularCone f, singularCone (geometric f) = {algebraMap k (Alg k) ∘ v} := by
  let ι := algebraMap k (Alg k)
  have dg : (geometric f).totalDegree = 3 := by
    change (MvPolynomial.map ι f).totalDegree = 3
    simpa only [totalDegree,support_map_of_injective f ι.injective] using deg
  have uniq := singularPlaneCubic_subsingleton dg irr
  obtain ⟨z,hz⟩ := nonempty
  have lift (i : Fin 2) : z i ∈ Set.range ι := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed ..).mpr
    intro σ
    have van (g : Poly k 2) : eval (σ ∘ z) (geometric g) = σ (eval z (geometric g)) := by
      simp only [geometric,eval_map]
      have h := (hom_eval₂ g ι σ.toAlgHom.toRingHom z).symm
      rw [show σ.toAlgHom.toRingHom.comp ι = ι from σ.toAlgHom.comp_algebraMap] at h
      exact h
    have hz' : σ ∘ z ∈ singularCone (geometric f) := by
      refine ⟨(van f).trans ((congrArg σ hz.1).trans (map_zero σ)),fun i ↦ ?_⟩
      change eval (σ ∘ z) (pderiv i (MvPolynomial.map ι f)) = 0
      rw [pderiv_map,show eval (σ ∘ z) (MvPolynomial.map ι (pderiv i f)) = _ from van (pderiv i f)]
      have h := hz.2 i
      simpa only [geometric,pderiv_map,h,map_zero] using congrArg σ h
    exact congrFun (uniq hz' hz) i
  choose v hv using lift
  have eq : ι ∘ v = z := funext hv
  have mem : v ∈ singularCone f := by
    refine ⟨ι.injective ?_,fun i ↦ ι.injective ?_⟩
    · rw [map_zero,MvPolynomial.map_eval,eq]; exact hz.1
    · rw [map_zero,MvPolynomial.map_eval,eq,← pderiv_map]; exact hz.2 i
  refine ⟨v,mem,Set.Subset.antisymm (fun y hy ↦ (uniq hy hz).trans eq.symm) ?_⟩
  exact Set.singleton_subset_iff.mpr (eq ▸ hz)

/-- The bound is uniform in the cubic. Its input height includes one and
the original affine coefficients, and it bounds the unique K-singularity. -/
theorem singularPlaneCubic_pointHeight (K : Type) [Field K] [NumberField K] :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (f : Poly K 2), f.totalDegree = 3 →
      Irreducible (geometric f) → (singularCone (geometric f)).Nonempty →
      ∃ v ∈ singularCone f, ∀ i, Height.mulHeight₁ (v i) ≤ C * Height.mulHeight (Fin.snoc (binaryCubicCoefficients f) 1)^A := by
  obtain ⟨C,A,hC,hA,bound⟩ := finiteIncidenceHeight_bound K 16 2 singularEquations []
  refine ⟨C,A,hC,hA,?_⟩
  intro f deg irr ex
  obtain ⟨v,hv,unique⟩ := singularPlaneCubic_descends f deg irr ex
  let ι := algebraMap K (Alg K)
  have dg : (geometric f).totalDegree = 3 := by
    change (MvPolynomial.map ι f).totalDegree = 3
    simpa only [totalDegree,support_map_of_injective f ι.injective] using deg
  have coeff : extendVec ι (binaryCubicCoefficients f) = binaryCubicCoefficients (geometric f) := by
    funext i; simp [ι,extendVec,binaryCubicCoefficients,geometric,coeff_map]
  have eq := singularEquations_fibre (geometric f) dg.le
  rw [← coeff,unique] at eq
  let t := binaryCubicCoefficients f
  let t' := extendVec ι t
  have S : {z : Vec (Alg K) 2 | (∀ g ∈ singularEquations, eval (Fin.append t' z) (MvPolynomial.map (Int.castRingHom _) g) = 0)
        ∧ ∀ g ∈ ([] : List (Poly ℤ 18)), eval (Fin.append t' z) (MvPolynomial.map (Int.castRingHom _) g) ≠ 0} =
      ({ι ∘ v} : Set _) := by simpa only [incidenceFibre,eval_map,t,t'] using eq
  refine ⟨v,hv,fun i ↦ ?_⟩
  have h := bound t (S ▸ Set.finite_singleton _) K (Algebra.ofId K (Alg K)) v
    (S ▸ Set.mem_singleton _) i
  simpa only [finrank_self,Nat.cast_one,div_one,Real.rpow_one,t] using h

end DimensionGrowth
