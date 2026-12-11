/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreParameters
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsGenericFinite
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Five affine directions on each four-dimensional component of the true
endpoint coefficient map in `Claim.lineAndIsolatedPoints`, including arbitrary further endpoint
cuts. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

/-- The second block contains the plane and the displacement direction;
varying the nonopposite scale independently adds the two polar directions. -/
theorem planeComponent_fiveDirections [Infinite k] [NeZero (2:k)] (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (finite : (M.base \ linearPoints U).Finite) (p : Vec k 4) (out : p∉U) (van : M.mapValue p=0)
    (S C : Set (Vec k (4+2))) (top : topComponent S C 4)
    (centre : ∀ z∈S,let b := back (m:=4) z 0; let r := back (m:=4) z 1
      b+r≠0 ∧ front (n:=2) z+(r/(b+r)) • p∈U) :
    5≤finrank k (outputDirections (pairCoefficients M p) C) := by
  let E := (finBasisOfFinrankEq k U two).equivFun.symm
  let A := U.subtype.comp E.toLinearMap
  let J := (jacobian M.outputs p).mulVecLin.comp A
  have injA : Function.Injective A := Subtype.val_injective.comp E.injective
  have injJ : Function.Injective J :=
    (lineAndPoints_isolatedDifferential M U two line finite out van).comp E.injective
  have rangeA : A.range=U := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩;exact (E x).property
    · intro hv;exact ⟨E.symm ⟨v,hv⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩
  have incl := planeParameters_mem_component A p S C top (fun z hz ↦ rangeA.symm ▸ centre z hz)
  have plane (u) : M.mapValue (A u)=0 := quaternaryBaseLine_values M U line _ (E u).property
  let e := (splitEndpointCoordinates k f 4).symm
  let L : Vec k 2 × (Vec k 2 × k) →ₗ[k] Vec k (f+4) :=
    { toFun := fun x ↦ e (J x.1,A x.2.1+x.2.2 • p)
      map_add' := by intro x y;rw [←map_add];apply congrArg e;ext <;> simp [add_smul] <;> abel
      map_smul' := by intro a x;rw [←map_smul];apply congrArg e;ext <;> simp [smul_add,mul_smul] }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,v,r⟩ h
    have both := e.injective (show e (J a,A v+r • p)=e 0 from h.trans e.map_zero.symm)
    have a0 := injJ ((congrArg Prod.fst both).trans J.map_zero.symm)
    have last : A v+r • p=0 := congrArg Prod.snd both
    have r0 : r=0 := by
      by_contra nr
      have mem : r • p∈A.range := ⟨-v,by rw [map_neg];exact (eq_neg_of_add_eq_zero_right last).symm⟩
      exact out ((Submodule.smul_mem_iff U nr).mp (rangeA ▸ mem))
    rw [r0,zero_smul,add_zero] at last
    exact Prod.ext a0 (Prod.ext (injA (last.trans A.map_zero.symm)) r0)
  let W := outputDirections (pairCoefficients M p) C
  let q := fun (u : Vec k 2) (s r : k) ↦ ((s*r*(1-r)) • u,u,-r)
  have coeff (u s r) : pairCoefficients M p (planeParameters A p u s r)=L (q u s r) := by
    rw [planeCoefficientFormula M A p van plane]
    change Fin.append _ (A u-r • p)=Fin.append (J ((s*r*(1-r)) • u)) (A u+(-r) • p)
    simp only [map_smul,neg_smul,sub_eq_add_neg,J,LinearMap.comp_apply]
  have hit (u s r) : L (q u s r)∈W := by
    have mem : pairCoefficients M p (planeParameters A p u s r)-pairCoefficients M p
      (planeParameters A p 0 0 0)∈W :=
      Submodule.subset_span ⟨_,incl u s r,_,incl 0 0 0,rfl⟩
    simpa only [coeff,show q 0 0 0=0 from by simp [q],map_zero,sub_zero] using mem
  have all (c : Vec k 2 × (Vec k 2 × k)) : L c∈W := by
    obtain ⟨a,v,r⟩ := c
    have two' := NeZero.ne (2:k)
    have eq : (a,v,r)=(-(2:k))⁻¹ • (q a 1 (-1)-q a 0 (-1)) + q v 0 0 + q 0 0 (-r) := by
      ext i <;> simp [q,Pi.smul_apply] <;> field_simp [two'] <;> ring
    rw [eq,map_add,map_add,map_smul,map_sub]
    exact W.add_mem (W.add_mem (W.smul_mem _ (W.sub_mem (hit a 1 (-1)) (hit a 0 (-1)))) (hit v 0 0))
      (hit 0 0 (-r))
  have restricted : Function.Injective (L.codRestrict W all) := fun _ _ h ↦
    inj (congrArg Subtype.val h)
  simpa [finrank_prod,finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective restricted

end DimensionGrowth.LinePoint
