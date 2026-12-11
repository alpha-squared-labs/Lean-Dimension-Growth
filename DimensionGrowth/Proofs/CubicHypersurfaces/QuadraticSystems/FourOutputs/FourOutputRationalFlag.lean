/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointCommonConjugateCore
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent of the three-space and six-space in the exceptional
four-output orbit. Common free slopes are independent quadrics that
factor through the quotient by the Galois hull. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def endpointFreeSlope (E : Endpoint k n f t) (x : Vec (Alg k) n) :
    Module.Dual (Alg k) (Vec (Alg k) n) :=
  (dotProductEquiv (Alg k) (Fin f) (fun i ↦ eval (E.frame x).2 (E.H i))).comp
    ((LinearMap.fst (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp E.frame.toLinearMap)

theorem endpointGaloisCore_free (E : Endpoint k n f t) : endpointGaloisCore E ≤ geometricEndpointFreePlane E := by
  let id := AlgEquiv.refl (R := k) (A₁ := Alg k)
  have eq : geometricPlaneAction n id (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
    apply SetLike.coe_injective
    rw [endpointAction_image]
    exact Set.image_id _
  exact eq ▸ iInf_le (fun σ : Alg k ≃ₐ[k] Alg k ↦ geometricPlaneAction n σ (geometricEndpointFreePlane E)) id

theorem endpointFreeSlope_eq (E : Endpoint k n f t) (u : Vec (Alg k) n) (hu : u ∈ geometricEndpointFreePlane E)
    (x : Vec (Alg k) n) :
    eval (x+u) (geometric E.F)-eval x (geometric E.F) = endpointFreeSlope E x u := by
  let H := fun i ↦ eval (E.frame x).2 (E.H i)
  have normal : (E.frame u).2 = 0 := hu
  rw [E.eqn,E.eqn,map_add]
  change ((E.frame x).1+(E.frame u).1) ⬝ᵥ (fun i ↦ eval ((E.frame x).2+(E.frame u).2) (E.H i))+
    eval ((E.frame x).2+(E.frame u).2) E.G-((E.frame x).1 ⬝ᵥ H+eval (E.frame x).2 E.G) = H ⬝ᵥ (E.frame u).1
  rw [normal,add_zero,add_dotProduct,dotProduct_comm H]
  change (E.frame x).1 ⬝ᵥ H + (E.frame u).1 ⬝ᵥ H + _ - ((E.frame x).1 ⬝ᵥ H+_) = (E.frame u).1 ⬝ᵥ H
  abel

/-- A slope belonging to the common core is invariant under every
translation in the Galois hull, on geometric points. -/
theorem endpointCoreSlope_invariant (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (u : Vec (Alg k) n) (hu : u ∈ endpointGaloisCore E) :
    ∀ z ∈ endpointGaloisHull E, ∀ x, endpointFreeSlope E (x+z) u = endpointFreeSlope E x u := by
  let A : Submodule (Alg k) (Vec (Alg k) n) := {
    carrier := {z | ∀ (s : Alg k) x, endpointFreeSlope E (x+s • z) u = endpointFreeSlope E x u}
    zero_mem' := by simp
    add_mem' := fun {z y} hz hy c x ↦ by rw [smul_add,←add_assoc,hy,hz]
    smul_mem' := fun a z hz c x ↦ by rw [smul_smul]; exact hz _ x }
  have free := endpointGaloisCore_free E hu
  have sub : endpointGaloisHull E ≤ A := by
    apply iSup_le
    intro σ z hz
    let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
    have inV : u ∈ V := iInf_le (fun τ : Alg k ≃ₐ[k] Alg k ↦ geometricPlaneAction n τ (geometricEndpointFreePlane E)) σ hu
    have law : endpointPlaneLaws E V := endpointPlaneLaws_conjugate E _ (geometricEndpointFreePlane_laws E) σ
    intro s x
    rw [←endpointFreeSlope_eq E u free,←endpointFreeSlope_eq E u free]
    have mixed := endpointMixedTranslation E V law two (s • z) u (V.smul_mem s hz) inV x
    linear_combination mixed
  intro z hz x
  simpa only [one_smul] using sub hz (1:Alg k) x

theorem endpointFreeSlopes_separate (E : Endpoint k n f t) (indep : LinearIndependent (Alg k) E.H)
    (u : Vec (Alg k) n) (free : u ∈ geometricEndpointFreePlane E) (zero : ∀ x, endpointFreeSlope E x u = 0) :
    u = 0 := by
  let a := (E.frame u).1
  have eq : ∑ i, a i • E.H i = 0 := by
    apply MvPolynomial.funext
    intro v
    have h := zero (E.frame.symm (0,v))
    change (fun i ↦ eval (E.frame (E.frame.symm (0,v))).2 (E.H i)) ⬝ᵥ a = 0 at h
    rw [E.frame.apply_symm_apply,dotProduct_comm] at h
    simpa [smul_eq_C_mul,dotProduct] using h
  have av : a = 0 := _root_.funext (Fintype.linearIndependent_iff.mp indep a eq)
  exact E.frame.map_eq_zero_iff.mp (Prod.ext av (show (E.frame u).2 = 0 from free))

/-- If the quotient by the hull has at most one dimension, evaluating
the common slopes at a single vector separates the entire common core. -/
theorem endpointHull_codimensionTwo (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (indep : LinearIndependent (Alg k) E.H) (core : 2 ≤ finrank (Alg k) (endpointGaloisCore E)) :
    finrank (Alg k) (endpointGaloisHull E)+2 ≤ n := by
  classical
  let K := Alg k
  let D := endpointGaloisHull E
  let I := endpointGaloisCore E
  obtain ⟨Y,compl⟩ := D.exists_isCompl
  let split := D.prodEquivOfIsCompl Y compl
  have sum := split.finrank_eq
  rw [Module.finrank_prod,finrank_fin_fun] at sum
  by_contra! small
  change n < finrank K D+2 at small
  change finrank K D+finrank K Y = n at sum
  obtain ⟨y,gen⟩ := (finrank_le_one_iff (K := K) (V := Y)).mp (by omega)
  let L := (endpointFreeSlope E y.val).comp I.subtype
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro u hu
    apply Subtype.ext
    apply endpointFreeSlopes_separate E indep u (endpointGaloisCore_free E u.property)
    intro x
    let z := (split.symm x).1
    let v := (split.symm x).2
    obtain ⟨a,ha⟩ := gen v
    have all : a • y.val+z.val = x := by
      rw [← show ((a • y : Y).val) = a • y.val from rfl,ha,add_comm]
      exact split.apply_symm_apply x
    rw [←all,endpointCoreSlope_invariant E two u u.property z z.property]
    change (fun i ↦ eval (E.frame (a • y.val)).2 (E.H i)) ⬝ᵥ (E.frame u.val).1 = 0
    have scale : (fun i ↦ eval (E.frame (a • y.val)).2 (E.H i)) =
        a^2 • (fun i ↦ eval (E.frame y.val).2 (E.H i)) := by
      rw [map_smul]
      exact _root_.funext fun i ↦ (E.quad i).eval_smul a (E.frame y.val).2
    rw [scale,smul_dotProduct,show (fun i ↦ eval (E.frame y.val).2 (E.H i)) ⬝ᵥ (E.frame u.val).1 = 0 from hu,smul_zero]))
  have bound := LinearMap.finrank_le_finrank_of_injective (f := L) inj
  rw [finrank_self] at bound
  change finrank K I ≤ 1 at bound
  exact (by change 2 ≤ finrank K I at core; omega)

/-- In the uncovered orbit the common three-plane and the containing
six-plane both descend in the original eight coordinates. -/
theorem endpointFourOutput_rationalFlag [Fintype k] (E : Endpoint k 8 4 4)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (two : (2 : Alg k) ≠ 0) :
    let U := geometricEndpointFreePlane E
    (∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction 8 τ U ≤ U ⊔ geometricPlaneAction 8 σ U) ∨
    (∃ I B : Submodule k (Vec k 8), finrank k I = 3 ∧ finrank k B = 6 ∧ I ≤ B ∧
      baseSpace I = endpointGaloisCore E ∧ baseSpace B = endpointGaloisHull E) := by
  classical
  intro U
  let D := endpointGaloisHull E
  let P (σ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction 8 σ U
  rcases endpointFourOutput_rationalCore E indep finite two with pair | ⟨I,ri,ei⟩
  · exact Or.inl pair
  by_cases pair : ∃ σ, ∀ τ, P τ ≤ U ⊔ P σ
  · exact Or.inl pair
  have Dlow : 6 ≤ finrank (Alg k) D := by
    by_contra! small
    apply pair
    by_cases all : ∀ τ, P τ ≤ U
    · exact ⟨AlgEquiv.refl,fun τ ↦ (all τ).trans le_sup_left⟩
    obtain ⟨σ,out⟩ := not_forall.mp all
    have le : U ⊔ P σ ≤ D := sup_le (endpointGaloisHull_contains E) (le_iSup P σ)
    have strict : U < U ⊔ P σ := lt_of_le_of_ne le_sup_left (fun h ↦ out (h ▸ le_sup_right))
    have jump := Submodule.finrank_lt_finrank_of_lt strict
    have dimU : finrank (Alg k) U = 4 := endpointFramePlane_finrank E.frame
    have equal : U ⊔ P σ = D := Submodule.eq_of_le_of_finrank_le le (by omega)
    exact ⟨σ,fun τ ↦ equal ▸ le_iSup P τ⟩
  have core : finrank (Alg k) (endpointGaloisCore E) = 3 := by rw [←ei,baseSpace_finrank,ri]
  have high := endpointHull_codimensionTwo E two indep (by omega)
  change finrank (Alg k) D+2 ≤ 8 at high
  have rankD : finrank (Alg k) D = 6 := by omega
  have eb := baseSpace_of_galoisStable D (endpointGaloisHull_stable E)
  refine Or.inr ⟨I,planeFieldPoints k D,ri,?_,?_,ei,eb⟩
  · rw [←baseSpace_finrank,eb,rankD]
  · intro v hv
    change extendVec (algebraMap k (Alg k)) v ∈ D
    apply endpointGaloisHull_contains E
    apply endpointGaloisCore_free E
    rw [←ei]
    exact Submodule.subset_span ⟨v,hv,rfl⟩

end DimensionGrowth
