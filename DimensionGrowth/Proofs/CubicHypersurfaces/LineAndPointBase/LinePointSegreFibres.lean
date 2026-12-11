/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointSegreProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks

/-! The two charts of the count with a base line and isolated points for a line and isolated base points.
The open chart maps with finite fibres to an affine coset of the projection
kernel. On the complementary hyperplane the differential at the chosen
point recovers both remaining coordinates after fixing s. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k]

private theorem tensor_level_dimension {f : ℕ} (A : Matrix (Fin f) (Fin 6) k) (w : Vec k f) :
    affineDim {z : Vec k 4 | A*ᵥtensor z=w ∧ z 1≠0} ≤ (finrank k A.mulVecLin.ker : ℕ) := by
  let P : Fin 6 → Poly k 4 := ![X 0*X 1,X 0*X 2,X 0*X 3,(X 1)^2,X 1*X 2,X 1*X 3]
  have pv (z : Vec k 4) (i : Fin 6) : eval z (P i)=tensor z i := by
    fin_cases i <;> simp [P,tensor]
  let eqn (j : Fin f) := (∑ i,C (A j i)*P i)-C (w j)
  let D : Chart k 4 := ⟨List.ofFn eqn,[X 1]⟩
  let S := {z : Vec k 4 | A*ᵥtensor z=w ∧ z 1≠0}
  have carrier : D.carrier=S := by
    ext z
    simp [D,S,Chart.carrier,eqn,pv,sub_eq_zero,funext_iff,mulVec,dotProduct]
  obtain ⟨b,bd⟩ := D.exists_bound
  have cm : ∃ b,complexity S b := ⟨_,carrier ▸ Chart.complexity_carrier bd⟩
  have dim := constructible_fibre_dimension S cm P (e:=0) (fun y ↦ by
    apply dimAtMost_zero_of_finite
    let T := {z : Vec k 4 | z∈S ∧ ∀ i,eval z (P i)=y i}
    rcases T.eq_empty_or_nonempty with h|⟨u,hu⟩
    · change T.Finite
      rw [h];exact Set.finite_empty
    apply (Set.toFinite ({u,-u} : Set (Vec k 4))).subset
    intro v hv
    have eq : tensor v=tensor u := funext fun i ↦ (pv v i).symm.trans ((hv.2 i).trans ((hu.2 i).symm.trans (pv u i)))
    exact (chartFibre hu.1.2 eq).imp_right (fun h ↦ Set.mem_singleton_iff.mpr h))
  have sub : ((fun z i ↦ eval z (P i)) '' S) ⊆ {t | A.mulVecLin t=w} := by
    rintro _ ⟨z,hz,rfl⟩
    change A*ᵥ(fun i ↦ eval z (P i))=w
    simpa only [pv] using hz.1
  simp only [Nat.cast_zero,add_zero] at dim
  exact dim.trans
    ((affineDim_mono sub).trans (affineDim_le_of_dimAtMost (affineLinearFibre_dimension A.mulVecLin w)))

private theorem boundary_level_dimension {f : ℕ} (M : NormalForms k 4 f) (e : Vec k 4 ≃ₗ[k] Vec k 4)
    (w : Vec k f) (read : ∀ x y : Vec k 4, x 1=0 → y 1=0 → x 0=y 0 →
      M.mapValue (e x)=w → M.mapValue (e y)=w → x=y) :
    affineDim {z : Vec k 4 | M.mapValue (e z)=w ∧ z 1=0}≤1 := by
  let S := {z : Vec k 4 | M.mapValue (e z)=w ∧ z 1=0}
  let Q (j : Fin f) := linearPullback e.toLinearMap (M.outputs j)-C (w j)
  let D : Chart k 4 := ⟨X 1 :: List.ofFn Q,[]⟩
  have carrier : D.carrier=S := by
    ext z
    simp [D,S,Q,Chart.carrier,sub_eq_zero,NormalForms.mapValue,funext_iff,eval_linearPullback,and_comm]
  let P : Fin 1 → Poly k 4 := fun _ ↦ X 0
  have bound := constructible_fibre_dimension S ⟨_,carrier ▸ Chart.complexity_carrier D.exists_bound.choose_spec⟩ P
    (e:=0) (fun y ↦ dimAtMost_zero_of_finite (Set.Subsingleton.finite (fun x hx z hz ↦
      read x z hx.1.2 hz.1.2 (by simpa [P] using (hx.2 0).trans (hz.2 0).symm) hx.1.1 hz.1.1)))
  simp only [Nat.cast_zero,add_zero] at bound
  exact bound.trans
    ((affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ]))

/-- At five or six outputs every nonzero geometric affine level has
dimension at most one if the base is a line with isolated points. -/
theorem smallFibres [NeZero (2:k)] {f : ℕ} (M : NormalForms k 4 f) (many : 5≤f)
    (shape : lineAndPoints M.base) (w : Vec k f) (nw : w≠0) : affineDim (M.fiber w)≤1 := by
  obtain ⟨U,two,line,fin,pt,on,out⟩ := shape
  let p := pt.rep
  obtain ⟨e,A,ep,eu,_,size,val⟩ := projection M U two line p out on
  have inject := lineAndPoints_isolatedDifferential M U two line fin out on
  let u (a b : k) : U := ⟨e ![0,0,a,b],eu a b⟩
  let J := (jacobian M.outputs p).mulVecLin.comp U.subtype
  have pair (a b : k) : J (u a b)=A*ᵥ![0,a,b,0,0,0] := by
    have add := M.value_add_on_base p (u a b) (quaternaryBaseLine_values M U line _ (u a b).property)
    rw [show M.mapValue p=0 from on,zero_add] at add
    have sum : p+(u a b).val=e ![1,0,a,b] := by
      rw [←ep,show (u a b).val=e ![0,0,a,b] from rfl,←map_add]
      apply congrArg e;funext j;fin_cases j <;> simp
    rw [sum,val] at add
    simpa [J,tensor] using add.symm
  have boundary := boundary_level_dimension M e w (fun x y xt yt same hx hy ↦ by
    have left : tensor x=![0,x 0*x 2,x 0*x 3,0,0,0] := by simp [tensor,xt]
    have right : tensor y=![0,y 0*y 2,y 0*y 3,0,0,0] := by simp [tensor,yt]
    have ns : x 0≠0 := by
      intro zero
      have zeroTensor : tensor x=0 := by rw [left,zero];funext j;fin_cases j <;> simp
      exact nw (hx.symm.trans ((val x).trans (by rw [zeroTensor,mulVec_zero])))
    have h := (pair (x 0*x 2) (x 0*x 3)).trans ((left ▸ (val x).symm.trans hx).trans
      (((right ▸ (val y).symm.trans hy)).symm.trans (pair (y 0*y 2) (y 0*y 3)).symm))
    have eq := e.injective (congrArg Subtype.val (inject h))
    change ![(0:k),0,x 0*x 2,x 0*x 3]=![0,0,y 0*y 2,y 0*y 3] at eq
    rw [←same] at eq
    funext i;fin_cases i
    · exact same
    · exact xt.trans yt.symm
    · exact mul_left_cancel₀ ns (congrFun eq 2)
    · exact mul_left_cancel₀ ns (congrFun eq 3))
  have chart := tensor_level_dimension A w
  have cap : affineDim {z : Vec k 4 | A*ᵥtensor z=w ∧ z 1≠0}≤1 :=
    chart.trans (by exact_mod_cast (show finrank k A.mulVecLin.ker≤1 by omega))
  have decomp : e.toLinearMap ⁻¹' M.fiber w =
      {z : Vec k 4 | A*ᵥtensor z=w ∧ z 1≠0} ∪ {z : Vec k 4 | M.mapValue (e z)=w ∧ z 1=0} := by
    ext z
    change M.mapValue (e z)=w ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [val]
    tauto
  have both := affineDim_le_of_dimAtMost (dimAtMost_union (dimAtMost_of_affineDim_le _ (d:=1) cap)
    (dimAtMost_of_affineDim_le _ (d:=1) boundary))
  rw [←decomp,affineDim_surjection_preimage _ e.surjective,LinearEquiv.ker] at both
  simpa using both

end DimensionGrowth.LinePoint
