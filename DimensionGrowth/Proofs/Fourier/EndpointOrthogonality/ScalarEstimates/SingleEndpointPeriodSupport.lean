/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticValueRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! Translation periods descend even when the free frame does not. The
orthogonal complement over the original field gives an exact support
whose codimension is at least the number of dependent outputs. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def endpointPeriods (E : Endpoint k n f t) : Submodule (Alg k) (Vec (Alg k) n) where
  carrier := {w | ∀ (a : Alg k) x, eval (x+a • w) (geometric E.F)=eval x (geometric E.F) ∧
    (x+a • w∈E.openSet ↔ x∈E.openSet)}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv a x ↦ by
    rw [smul_add,←add_assoc]
    exact ⟨(hv a _).1.trans (hu a x).1,(hv a _).2.trans (hu a x).2⟩
  smul_mem' := fun a u hu b x ↦ by rw [smul_smul];exact hu _ x

theorem endpointPeriods_stable (E : Endpoint k n f t) (σ : Alg k ≃ₐ[k] Alg k) :
    extendVec (n:=n) σ.toRingHom '' (endpointPeriods E : Set _)=(endpointPeriods E : Set _) := by
  have into (τ : Alg k ≃ₐ[k] Alg k) (w : Vec (Alg k) n) (hw : w∈endpointPeriods E) :
      extendVec τ.toRingHom w∈endpointPeriods E := by
    let c := extendVec (n:=n) τ.toRingHom
    have fixed : MvPolynomial.map τ.toRingHom (geometric E.F)=geometric E.F := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun ι ↦ MvPolynomial.map ι E.F) (RingHom.ext fun a ↦ τ.commutes a)
    have mapF (z) : eval (c z) (geometric E.F)=τ (eval z (geometric E.F)) :=
      (congrArg (eval (c z)) fixed).symm.trans (MvPolynomial.map_eval ..).symm
    intro a x
    obtain ⟨b,rfl⟩ := τ.surjective a
    let y := extendVec τ.symm.toRingHom x
    have eq : c y=x := funext fun i ↦ τ.apply_symm_apply (x i)
    have add : c (y+b • w)=x+τ b • c w := by
      rw [←eq];exact funext fun i ↦ (map_add τ (y i) (b*w i)).trans (congrArg (_+·) (τ.map_mul ..))
    change eval (x+τ b • c w) _=_ ∧ (x+τ b • c w∈_ ↔ _)
    rw [←add,←eq,mapF,mapF,E.descent,E.descent]
    exact ⟨congrArg τ (hw b y).1,(hw b y).2⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩;exact into σ w hw
  · intro w hw
    exact ⟨extendVec σ.symm.toRingHom w,into σ.symm w hw,funext fun i ↦ σ.apply_symm_apply (w i)⟩

theorem endpointPeriods_of_zeroOutput (E : Endpoint k n f t) (a : Vec (Alg k) f)
    (dead : ∀ z,dot a (endpointOutputValue E z)=0) : endpointFreeLift E a∈endpointPeriods E := by
  intro s x
  have lift : E.frame (s • endpointFreeLift E a)=(s • a,0) := by
    rw [map_smul,show E.frame (endpointFreeLift E a)=(a,0) from E.frame.apply_symm_apply _]
    exact Prod.ext rfl (smul_zero _)
  have orth (z) : (s • a) ⬝ᵥ endpointOutputValue E z=0 :=
    by rw [smul_dotProduct,show a ⬝ᵥ endpointOutputValue E z=0 from dead z,smul_zero]
  have law := (geometricEndpointFreePlane_laws E).2.2 (s • endpointFreeLift E a)
    (show s • endpointFreeLift E a∈geometricEndpointFreePlane E from congrArg Prod.snd lift) x
  refine ⟨?_,law⟩
  rw [E.eqn,E.eqn,map_add,lift]
  change ((E.frame x).1+s • a) ⬝ᵥ endpointOutputValue E ((E.frame x).2+0)+
      eval ((E.frame x).2+0) E.G=_
  rw [add_zero,add_dotProduct,orth,add_zero]
  rfl

theorem endpointPeriods_rank (E : Endpoint k n f t) :
    f ≤ endpointOutputValueRank E + finrank (Alg k) (endpointPeriods E) := by
  let W := Submodule.span (Alg k) (Set.range (endpointOutputValue E))
  let U := coordinateAnnihilator W
  have inc : U.map (endpointFreeLift E)≤endpointPeriods E := by
    rintro _ ⟨a,ha,rfl⟩
    exact endpointPeriods_of_zeroOutput E a (fun z ↦ (mem_coordinateAnnihilator W _).mp ha _ (Submodule.subset_span ⟨z,rfl⟩))
  have inj : Function.Injective (endpointFreeLift E) := fun a b h ↦ congrArg Prod.fst (E.frame.symm.injective h)
  have eq := (Submodule.equivMapOfInjective _ inj U).finrank_eq
  have h := Submodule.finrank_mono inc
  have size := coordinateAnnihilator_rank W
  change f≤finrank (Alg k) W+_
  change finrank (Alg k) W+finrank (Alg k) U=f at size
  omega

theorem singleFT_zero_of_periodSpace [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (V : Submodule k (Vec k n)) (g : Vec k n → ℂ) (period : ∀ v∈V,∀ x,g (x+v)=g x)
    (l : Vec k n) (out : l∉coordinateAnnihilator V) : singleFT ψ g l=0 := by
  classical
  rw [mem_coordinateAnnihilator] at out
  push Not at out
  obtain ⟨v,hv,off⟩ := out
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  let w := (a/(l ⬝ᵥ v)) • v
  have orth : ψ (dot l w)≠1 := by
    change ψ (l ⬝ᵥ ((a/(l ⬝ᵥ v)) • v))≠1
    rwa [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ a off]
  have shift (x) : g (x+w)*ψ (dot l (x+w))=g x*ψ (dot l x)*ψ (dot l w) := by
    rw [period w (V.smul_mem _ hv),show dot l (x+w)=dot l x+dot l w from dotProduct_add ..,AddChar.map_add_eq_mul,mul_assoc]
  have eq := Equiv.sum_comp (Equiv.addRight w) (fun x ↦ g x*ψ (dot l x))
  change (∑ x,g (x+w)*ψ (dot l (x+w)))=singleFT ψ g l at eq
  simp_rw [shift] at eq
  rw [←Finset.sum_mul] at eq
  exact (mul_eq_zero.mp (show singleFT ψ g l*(ψ (dot l w)-1)=0 by rw [mul_sub,mul_one];exact sub_eq_zero.mpr eq)).resolve_right (sub_ne_zero.mpr orth)

theorem endpointPeriods_centered [Fintype k] (E : Endpoint k n f t)
    (v : Vec k n) (hv : v∈planeFieldPoints k (endpointPeriods E)) (x : Vec k n) :
    centered E.F {y | geomGrid E.openSet y} (x+v)=centered E.F {y | geomGrid E.openSet y} x := by
  classical
  let ι := algebraMap k (Alg k)
  let ex := extendVec (n:=n) ι
  have v' : ex v∈endpointPeriods E := hv
  have h := v' (1:Alg k) (ex x)
  have plus : ex (x+v)=ex x+ex v := funext fun i ↦ ι.map_add _ _
  rw [one_smul,←plus] at h
  have val (y : Vec k n) : eval (ex y) (geometric E.F)=ι (eval y E.F) := (MvPolynomial.map_eval ..).symm
  have eq : eval (x+v) E.F=eval x E.F := ι.injective ((val _).symm.trans (h.1.trans (val _)))
  change (if ex (x+v)∈E.openSet then (if eval (x+v) E.F=0 then (1:ℂ) else 0)-_ else 0)=
    (if ex x∈E.openSet then (if eval x E.F=0 then (1:ℂ) else 0)-_ else 0)
  rw [h.2,eq]

/-- Uniform exact support from the common periods of the equation and mask. -/
theorem singleEndpoint_periodSupport [Fintype k] (E : Endpoint k n f t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (j : ℕ) (size : j≤f-endpointOutputValueRank E) :
    ∃ S : Set (Vec (Alg k) n),complexity S (n+(n+1)+1) ∧ codimAtLeast S j ∧
      ∀ l,¬geomGrid S l → E.original ψ 0 l false=0 := by
  let V := planeFieldPoints k (endpointPeriods E)
  let U := coordinateAnnihilator V
  have desc : baseSpace V=endpointPeriods E := baseSpace_of_galoisStable _ (endpointPeriods_stable E)
  have ep := endpointPeriods_rank E
  rw [←desc,baseSpace_finrank] at ep
  have cut := coordinateAnnihilator_rank V
  change finrank k V+finrank k U=n at cut
  refine ⟨baseSpace U,quadricZeroCentre_linearSpace_complexity _,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [subspace_affineDim,baseSpace_finrank]
    exact_mod_cast (show finrank k U≤n-j by omega)
  · intro l outside
    rw [singleEndpoint_original_eq_centeredFT E ψ nt]
    apply singleFT_zero_of_periodSpace ψ nt V _ (endpointPeriods_centered E) l
    exact fun hl ↦ outside (Submodule.subset_span ⟨l,hl,rfl⟩)

end DimensionGrowth
