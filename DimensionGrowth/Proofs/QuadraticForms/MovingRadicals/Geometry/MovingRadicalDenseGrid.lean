/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseGround
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseExtension
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActiveScale
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension

/-! A bounded geometric support of codimension seven for every
original displacement and frequency in the dense scalar contribution. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

theorem densePlaneGrid : ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k 7) (I : Fin 6 ↪ Fin 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    (∀ q : Vec (Alg k) 2,q≠0 → 3≤(geometricMember P q).rank) →
    ∀ (keep : Vec k 2 → Prop) (s t : Vec k 2),keep s → keep t → s 0*t 1-s 1*t 0≠0 →
    (∀ t,keep t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,keep t → eta P t=0) → let V := curveFrequencySpace P keep
    finrank k V≤5 → ∃ S : Set (Vec (Alg k) 18),complexity S B ∧ codimAtLeast S 7 ∧
      ∀ z : Vec k 18,front (n:=2) (gradientAt F (front (m:=9) (n:=9) z))∈V → front (m:=7) (n:=2) (back (m:=9) (n:=9) z)∈V →
      densePhysical (principalPencil P I) I F z → geomGrid S z := by
  obtain ⟨B,size⟩ := denseJoint_complexity
  refine ⟨B,?_⟩
  intro k _ _ _ _ card P I F hom full model floor keep s t hs ht apart chart van V dim
  obtain ⟨a,b,sub,land⟩ := denseGround_support P I F keep chart van s t hs ht
  let ι := algebraMap k (Alg k)
  let E := P.mapCoefficients ι
  let s' := extendVec ι s
  let t' := extendVec ι t
  let V' := baseSpace V
  let F' := geometric F
  let a' := extendVec ι a
  let b' := extendVec ι b
  let S := denseJoint F' V' (E.matrix s') I a' b' s' t'
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  have mat : E.matrix s'=(P.matrix s).map ι := matrix_map_direction P ι s
  have rk : (E.matrix s').rank=6 := by rw [mat,matrixRank_map,(chart s hs).1]
  have nd : ((E.matrix s').submatrix I I).det≠0 := by
    rw [mat,show ((P.matrix s).map ι).submatrix I I=((P.matrix s).submatrix I I).map ι from rfl]
    change (ι.mapMatrix ((P.matrix s).submatrix I I)).det≠0
    rw [←RingHom.map_det];exact (map_ne_zero ι).mpr (chart s hs).2
  have sub' : V'≤(E.matrix s').mulVecLin.range := by
    apply span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨y,hy⟩ := sub hv
    refine ⟨extendVec ι y,?_⟩
    change (E.matrix s')*ᵥ (extendVec ι y)=extendVec ι v
    rw [mat,←hy];ext i;simp [mulVec,dotProduct,extendVec]
  have extSplit := P.splitModel_baseChange card hom (fun z ↦ by
    simpa only [show Fin.append (front (m:=7) (n:=2) z) (back (m:=7) (n:=2) z)=z from Fin.append_castAdd_natAdd] using model (front (m:=7) (n:=2) z) (back (m:=7) (n:=2) z)) ι
  have split (x : Vec (Alg k) 7) (u : Vec (Alg k) 2) := extSplit (Fin.append x u)
  have head (x : Vec (Alg k) 7) (u : Vec (Alg k) 2) : front (n:=2) (Fin.append x u)=x := funext (Fin.append_left x u)
  have tail (x : Vec (Alg k) 7) (u : Vec (Alg k) 2) : back (m:=7) (Fin.append x u)=u := funext (Fin.append_right x u)
  simp only [head,tail] at split
  have apart' : s' 0*t' 1-s' 1*t' 0≠0 := (show _=ι (s 0*t 1-s 1*t 0) by rw [map_sub,map_mul,map_mul]) ▸ (map_ne_zero ι).mpr apart
  refine ⟨S,size _ _ _ _ _ _ _ _ _ (hom.map ι),denseJoint_codim E (hom.map ι) ((effective_baseChange F).trans full) floor split V'
    ((baseSpace_finrank V).le.trans dim) I s' t' rk nd sub' apart' a' b',?_⟩
  intro z g v dense
  change geomGrid (denseJoint F' V' (E.matrix s') I a' b' s' t') z
  rw [mat]
  exact denseJoint_extend F V _ I a b s t z (land z g v dense)

end DimensionGrowth.MovingRadical
