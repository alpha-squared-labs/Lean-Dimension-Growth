/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreDirections
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry

/-! Zero-centre strata in the count with a base line and isolated points. A centre off the line is confined
to the finite set of external radial lines. A four-dimensional component
therefore comes from the marked plane and forces an external displacement. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

def centrePoint (p : Vec k 4) (z : Vec k (4+2)) : Vec k 4 :=
  front z+(back z 1/(back z 0+back z 1)) • p

theorem centrePoint_zero (M : NormalForms k 4 f) (p : Vec k 4) (v : Vec k f)
    {z} (hz : z∈zeroCentreEndpointFiber M p v) : M.mapValue (centrePoint p z)=0 := by
  let s := back z 0+back z 1
  have ns : s≠0 := right_ne_zero_of_mul hz.1.1
  have eq : s • centrePoint p z=s • front z+back z 1 • p := by
    rw [centrePoint,smul_add,smul_smul,show s*(back z 1/(back z 0+back z 1))=back z 1 by change s*(back z 1/s)=_;field_simp]
  have root := zeroCentre_clearedValue M p v hz
  change M.mapValue (s • front z+back z 1 • p)=0 at root
  rw [←eq,M.quadraticValue_scale] at root
  exact (smul_eq_zero.mp root).resolve_left (pow_ne_zero 2 ns)

/-- Centres outside the marked plane use one radial parameter and the
two original multipliers, on every displacement and frequency. -/
theorem externalCentres [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (p : Vec k 4) (v : Vec k f) :
    dimAtMost {z∈zeroCentreEndpointFiber M p v | centrePoint p z∉U} 3 := by
  let B := {x : Vec k 4 | x∉U ∧ M.mapValue x=0}
  let s : Poly k (4+2) := X ((0:Fin 2).natAdd 4)
  let r : Poly k (4+2) := X ((1:Fin 2).natAdd 4)
  let G : Fin (4+2) → Poly k (4+2) := Fin.append (fun i ↦ X (i.castAdd 2)-r*C (p i)) ![s*(1-r),s*r]
  apply dimAtMost_of_affineDim_le
  have sub : {z∈zeroCentreEndpointFiber M p v | centrePoint p z∉U}⊆parametrizedImage B G := by
    rintro z ⟨hz,out⟩
    let b := back z 0
    let a := back z 1
    let σ := b+a
    let ρ := a/σ
    have ne : σ≠0 := right_ne_zero_of_mul hz.1.1
    have ar : σ*ρ=a := by dsimp [ρ];field_simp
    have br : σ*(1-ρ)=b := by rw [mul_sub,mul_one,ar];dsimp [σ];ring
    refine ⟨centrePoint p z,⟨out,centrePoint_zero M p v hz⟩,![σ,ρ],?_⟩
    funext i
    cases i using Fin.addCases with
    | left i =>
      change eval _ (G (i.castAdd 2))=front z i
      simp only [G,r,Fin.append_left,Fin.append_right,map_sub,map_mul,eval_X,eval_C,Matrix.cons_val_one,Matrix.cons_val_zero]
      change front z i+ρ*p i-ρ*p i=front z i
      abel
    | right i =>
      change eval _ (G (i.natAdd 4))=back z i
      rw [show G (i.natAdd 4)=![s*(1-r),s*r] i from Fin.append_right ..]
      fin_cases i
      · change eval _ (s*(1-r))=b
        simpa only [s,r,map_mul,map_sub,map_one,eval_X,Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using br
      · change eval _ (s*r)=a
        simpa only [s,r,map_mul,eval_X,Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using ar
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension B G).trans
    (by exact (add_le_add_left (affineDim_le_of_dimAtMost (retainedZeroDimension M U fin)) (2:WithBot ℕ∞)).trans (by decide)))

theorem zeroLevel [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (fin : (M.base \ linearPoints U).Finite) : dimAtMost (M.fiber 0) 2 := by
  have plane : dimAtMost (U : Set (Vec k 4)) (2:ℕ) :=
    dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,two])
  have rays := retainedZeroDimension M U fin
  have small : dimAtMost {x : Vec k 4 | x∉U ∧ M.mapValue x=0} (2:ℕ) :=
    dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost rays).trans (by decide))
  apply dimAtMost_subset _ (dimAtMost_union plane small)
  intro x hx
  by_cases h : x∈U
  · exact Or.inl h
  · exact Or.inr ⟨h,hx⟩

/-- If the displacement lies in the marked plane, a plane centre would
put the first endpoint on the base, excluded by the two nonzero outputs. -/
theorem planeDisplacement [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (p : Vec k 4) (v : Vec k f) (pin : p∈U) : dimAtMost (zeroCentreEndpointFiber M p v) 3 := by
  apply dimAtMost_subset _ (externalCentres M U fin p v)
  intro z hz
  refine ⟨hz,fun inU ↦ hz.1.2.1 (quaternaryBaseLine_values M U line _ ?_)⟩
  have h := U.sub_mem inU (U.smul_mem (back z 1/(back z 0+back z 1)) pin)
  simpa only [centrePoint,add_sub_cancel_right] using h

/-- A four-dimensional surviving zero-centre incidence must have
zero frequency and its displacement on an external base ray. -/
theorem fourDimensionalDisplacement [IsAlgClosed k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (p : Vec k 4) (v : Vec k f) {S : Set (Vec k (4+2))} (sub : S⊆zeroCentreEndpointFiber M p v)
    (large : 4≤affineDim S) : (p∉U ∧ M.mapValue p=0) ∧ v=0 := by
  have dim := large.trans (affineDim_mono sub)
  have high (low : dimAtMost (zeroCentreEndpointFiber M p v) (3:ℕ)) : False :=
    (by decide : ¬(4:WithBot ℕ∞)≤3) (dim.trans (affineDim_le_of_dimAtMost low))
  have out : p∉U := fun hp ↦ high (planeDisplacement M U line fin p v hp)
  have root : M.mapValue p=0 := by
    by_contra nv
    exact high (zeroCentreEndpointFiber_fixedU_dimAtMost M p v 2 nv (zeroLevel M U two fin))
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with e|ne
  · exact (high (Or.inl e)).elim
  exact ⟨⟨out,root⟩,zeroCentre_zeroDisplacement_output M p v root ne⟩

/-- The displacement-frequency support of a fourfold has codimension
at least f+3 in the original four plus f variables. -/
theorem externalZeroFrequency_codim [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) :
    codimAtLeast {z : Vec k (4+f) | (front z∉U ∧ M.mapValue (front z)=0) ∧ (back z : Vec k f)=0} (f+3) := by
  let S := {x : Vec k 4 | x∉U ∧ M.mapValue x=0}
  let G : Fin (4+f) → Poly k (4+0) := Fin.append (fun i ↦ X (i.castAdd 0)) (fun _ ↦ 0)
  have sub : {z : Vec k (4+f) | (front z∉U ∧ M.mapValue (front z)=0) ∧ (back z : Vec k f)=0}⊆
      parametrizedImage S G := by
    rintro z ⟨root,zero⟩
    refine ⟨front z,root,Fin.elim0,?_⟩
    funext i
    cases i using Fin.addCases with
    | left i => simp [G,front]
    | right i => change eval _ (G (i.natAdd 4))=back z i;rw [zero];simp [G]
  refine Or.inr ⟨by omega,?_⟩
  rw [show 4+f-(f+3)=1 by omega]
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension S G).trans
    (by simpa using affineDim_le_of_dimAtMost (retainedZeroDimension M U fin)))

end DimensionGrowth.LinePoint
