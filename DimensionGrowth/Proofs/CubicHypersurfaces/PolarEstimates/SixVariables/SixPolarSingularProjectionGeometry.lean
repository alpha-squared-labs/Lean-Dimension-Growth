/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock

/-! Six independent quaternary outputs force the normal projections of
any two singular six-planes into a common line. No origin of the planes
in a Galois orbit is assumed. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:Alg k)]

theorem sixPolar_singularVariation (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (V : Submodule (Alg k) (Vec (Alg k) 10)) (rk : finrank (Alg k) V=6)
    (sing : (V:Set _)⊆singularCone (geometric E.F)) :
    let H := (endpointNormalForms E indep).mapValue
    ∃ J : Submodule (Alg k) (Vec (Alg k) 6),finrank (Alg k) J≤finrank (Alg k) (V.map (endpointNormalProjection E)) ∧
      ∀ p∈V.map (endpointNormalProjection E),∀ x,H (x+p)-H x∈J := by
  intro H
  let K := Alg k
  let U := geometricEndpointFreePlane E
  let I := V.comap (endpointFreeLift E)
  let e := dotProductEquiv K (Fin 6)
  let J := I.dualAnnihilator.comap e.toLinearMap
  have le : finrank K J≤finrank K I.dualAnnihilator := by
    let L := (e.toLinearMap.comp J.subtype).codRestrict I.dualAnnihilator (fun a ↦ a.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=L) (fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)))
  have split := endpointFreeIntersectionRank E V
  have dims := Subspace.finrank_add_finrank_dualAnnihilator_eq I
  rw [finrank_fin_fun] at dims
  change finrank K I+finrank K (V.map (endpointNormalProjection E))=finrank K V at split
  change finrank K I+finrank K I.dualAnnihilator=6 at dims
  have rr : finrank K V=6 := rk
  refine ⟨J,show finrank K J≤finrank K (V.map (endpointNormalProjection E)) by omega,?_⟩
  rintro p ⟨v,hv,rfl⟩ x
  change e (H (x+endpointNormalProjection E v)-H x)∈I.dualAnnihilator
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  let M := endpointNormalForms E indep
  have uSing : (U:Set _)⊆singularCone (geometric E.F) :=
    fun u hu ↦ M.singular_of_normalZero E.frame.toLinearMap E.eqn u hu
  let u := endpointFreeLift E a
  have eu : E.frame u=(a,0) := E.frame.apply_symm_apply _
  have free : u∈U := show (E.frame u).2=0 from congrArg Prod.snd eu
  let z := E.frame.symm (0,x)
  have ez : E.frame z=(0,x) := E.frame.apply_symm_apply _
  have shift := cubicPolar_twoPlaneCore (endpoint_geometricHomogeneous E) U V
    (fun u hu ↦ funext (uSing hu).2) (fun v hv ↦ funext (sing hv).2)
    (a:=u) (d:=v) ⟨free,ha⟩ ((show V≤U⊔V from le_sup_right) hv) z
  rw [endpointFreeSlope_polar E u free,endpointFreeSlope_polar E u free] at shift
  change H ((E.frame (z+v)).2) ⬝ᵥ (E.frame u).1=H ((E.frame z).2) ⬝ᵥ (E.frame u).1 at shift
  rw [map_add,ez,eu] at shift
  change (H (x+endpointNormalProjection E v)-H x) ⬝ᵥ a=0
  rw [sub_dotProduct]
  exact sub_eq_zero.mpr shift

/-- The rank inequality for translations applies to both singular
planes at once; the six independent quadrics exclude two directions. -/
theorem sixPolar_singularProjections (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (V W : Submodule (Alg k) (Vec (Alg k) 10)) (rv : finrank (Alg k) V=6) (rw : finrank (Alg k) W=6)
    (sv : (V:Set _)⊆singularCone (geometric E.F)) (sw : (W:Set _)⊆singularCone (geometric E.F)) :
    finrank (Alg k) (V.map (endpointNormalProjection E)⊔W.map (endpointNormalProjection E) : Submodule (Alg k) _)≤1 := by
  let K := Alg k
  let M := endpointNormalForms E indep
  let Z := V.map (endpointNormalProjection E)
  let Y := W.map (endpointNormalProjection E)
  obtain ⟨A,ra,varA⟩ := sixPolar_singularVariation E indep V rv sv
  obtain ⟨B,rb,varB⟩ := sixPolar_singularVariation E indep W rw sw
  have small (L : Submodule K (Vec K 4)) (J : Submodule K (Vec K 6)) (rank : finrank K J≤finrank K L)
      (var : ∀ p∈L,∀ x,M.mapValue (x+p)-M.mapValue x∈J) : finrank K L≤1 := by
    have bound := quaternaryOutputs_variationDimension M L J var
    have n := L.finrank_le.trans_eq (finrank_fin_fun K)
    generalize finrank K L=r,finrank K J=s at *
    interval_cases r <;> norm_num [Nat.multichoose_eq] at * <;> omega
  have za := small Z A ra varA
  have yb := small Y B rb varB
  have upper {n : ℕ} (L J : Submodule K (Vec K n)) : finrank K (L⊔J : Submodule K _)≤finrank K L+finrank K J :=
    (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq L J)
  have dim : finrank K (Z⊔Y : Submodule K _)≤2 := (upper Z Y).trans (Nat.add_le_add za yb)
  have cod : finrank K (A⊔B : Submodule K _)≤2 := (upper A B).trans (Nat.add_le_add (ra.trans za) (rb.trans yb))
  have var (p) (hp : p∈Z⊔Y) (x) : M.mapValue (x+p)-M.mapValue x∈A⊔B := by
    obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hp
    have left : M.mapValue (x+r)-M.mapValue x∈A⊔B := (show A≤A⊔B from le_sup_left) (varA r hr x)
    have right : M.mapValue (x+r+s)-M.mapValue (x+r)∈A⊔B := (show B≤A⊔B from le_sup_right) (varB s hs (x+r))
    simpa only [sub_add_sub_cancel,add_assoc] using (A⊔B).add_mem right left
  have cap := quaternaryOutputs_variationDimension M (Z⊔Y) (A⊔B) var
  change finrank K (Z⊔Y : Submodule K _)≤1
  by_contra! high
  have two : finrank K (Z⊔Y : Submodule K _)=2 := by omega
  rw [two] at cap
  norm_num [Nat.multichoose_eq] at cap
  change 3≤finrank K (A⊔B : Submodule K _) at cap
  omega

end DimensionGrowth
