/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! The differential of the projection of the cubic scroll. The rank-one
locus is the omitted normal axis. At least one normal has rank three. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [NeZero (2:k)]

private def momentDerivative (x : Vec k 2) : Vec k 2 →ₗ[k] Vec k 3 where
  toFun := binaryMomentPolar x
  map_add' a b := by funext i;fin_cases i <;> simp [binaryMomentPolar] <;> ring
  map_smul' r a := by funext i;fin_cases i <;> simp [binaryMomentPolar,smul_eq_mul] <;> ring

private theorem momentDerivative_injective (x : Vec k 2) (hx : x≠0) :
    Function.Injective (momentDerivative x) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro y hy
  by_contra ny
  exact polar_ne_zero (NeZero.ne (2:k)) hx ny hy

omit [NeZero (2:k)] in
private theorem moment_add (x y : Vec k 2) :
    binaryMomentValue (x+y)=binaryMomentValue x+binaryMomentPolar x y+binaryMomentValue y := by
  funext i
  fin_cases i <;> simp [binaryMomentValue,binaryMomentPolar] <;> ring

omit [NeZero (2:k)] in
private theorem base_add (a b : Vec k 4) : binaryPart (a+b)=binaryPart a+binaryPart b := by
  funext i;fin_cases i <;> rfl

private def liftDirection (x : Vec k 2) (z : k) : Vec k 4 := ![0,x 0,x 1,z]

omit [NeZero (2:k)] in
private theorem lift_base (x : Vec k 2) (z : k) : binaryPart (liftDirection x z)=x := by
  funext i;fin_cases i <;> rfl

private theorem Frame.differential {M : NormalForms k 4 4} (D : Frame M) (p : Vec k 4)
    (x : Vec k 2) (z : k) :
    let t := D.source p
    let a := binaryPart t
    let g := binaryMomentPolar a x
    D.output ((jacobian M.outputs p).mulVecLin (D.source.symm (liftDirection x z)))=
      (D.q g,D.h g+t 3 • x+z • a) := by
  intro t a g
  let u := D.source.symm (liftDirection x z)
  have inc : M.mapValue (p+u)=M.mapValue p+(jacobian M.outputs p).mulVecLin u+M.mapValue u := by
    funext i
    change eval (p+u) _=(M.mapValue p i+(jacobian M.outputs p).row i ⬝ᵥ u)+M.mapValue u i
    rw [add_comm p u,quadric_normalIncrement (M.quadratic i),M.jacobian_quadric_row]
    change _=eval p _+_+eval u _
    abel
  have h := congrArg D.output inc
  simp only [map_add,D.values,show D.source u=liftDirection x z from D.source.apply_symm_apply _,
    base_add,lift_base,moment_add,Pi.add_apply,add_smul,smul_add] at h
  apply Prod.ext
  · have eq := congrArg Prod.fst h
    change _+D.q g+_= _+_+_ at eq
    exact (add_left_cancel (add_right_cancel eq)).symm
  · have eq := congrArg Prod.snd h
    dsimp only [Prod.snd_add] at eq
    change _+D.h g+_+(t 3 • a+z • a+(t 3 • x+z • x))=
      D.h (binaryMomentValue a)+t 3 • a+(D.output ((jacobian M.outputs p).mulVecLin u)).2+_ at eq
    apply add_left_cancel (a:=D.h (binaryMomentValue a)+t 3 • a)
    apply add_right_cancel (b:=D.h (binaryMomentValue x)+z • x)
    exact eq.symm.trans (by dsimp only [a,t,g];abel)

private theorem horizontal_active {M : NormalForms k 4 4} (D : Frame M) (a : Vec k 2) (ha : a≠0) :
    ∃ x : Vec k 2,D.q (binaryMomentPolar a x)≠0 := by
  by_contra! h
  let A := momentDerivative a
  have sub : A.range≤D.q.ker := by rintro _ ⟨x,rfl⟩;exact h x
  have upper := Submodule.finrank_mono sub
  have ker := D.q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr D.ontoQ,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  rw [LinearMap.finrank_range_of_inj (momentDerivative_injective a ha),finrank_fin_fun] at upper
  omega

/-- All three active ternary coordinates vanish at a normal of differential
rank at most one. This holds for any omitted coordinate and any residual cubic. -/
theorem Frame.lowJacobian {M : NormalForms k 4 4} (D : Frame M) (p : Vec k 4)
    (low : (jacobian M.outputs p).rank≤1) : Fin.tail (D.source p)=0 := by
  let a := binaryPart (D.source p)
  let z := (D.source p) 3
  let J := (jacobian M.outputs p).mulVecLin
  let U := J.range.map D.output.toLinearMap
  have cap : finrank k U≤1 := (Submodule.finrank_map_le ..).trans ((Matrix.finrank_range_mulVecLin _).le.trans low)
  have mem (x : Vec k 2) (r : k) : (D.q (binaryMomentPolar a x),D.h (binaryMomentPolar a x)+z • x+r • a)∈U :=
    D.differential p x r ▸ ⟨_,⟨_,rfl⟩,rfl⟩
  have zeros : (![0,0,0] : Vec k 3)=0 := by funext i;fin_cases i <;> rfl
  have active : a=0 := by
    by_contra ha
    have v : ((0:Vec k 2),a)∈U := by simpa [binaryMomentPolar,zeros] using mem 0 1
    have nz : ((0:Vec k 2),a)≠0 := fun eq ↦ ha (congrArg Prod.snd eq)
    have line : k ∙ ((0:Vec k 2),a)=U := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v)) (by simpa [finrank_span_singleton nz] using cap)
    obtain ⟨x,hx⟩ := horizontal_active D a ha
    obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp (line.symm ▸ mem x 0)
    exact hx (by simpa using (congrArg Prod.fst eq).symm)
  have hz : z=0 := by
    by_contra nz
    let A := LinearMap.inr k (Vec k 2) (Vec k 2)
    have sub : A.range≤U := by
      rintro _ ⟨x,rfl⟩
      simpa [A,active,binaryMomentPolar,smul_smul,nz,zeros] using mem (z⁻¹ • x) 0
    have dim := Submodule.finrank_mono sub
    rw [LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R:=k)),finrank_fin_fun] at dim
    omega
  have a₀ : (D.source p) 1=0 := congrFun active 0
  have a₁ : (D.source p) 2=0 := congrFun active 1
  funext i
  fin_cases i <;> first | exact a₀ | exact a₁ | exact hz

end DimensionGrowth.SingleLineCubicScroll
