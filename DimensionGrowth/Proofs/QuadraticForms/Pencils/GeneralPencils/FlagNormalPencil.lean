/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFlagPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagCutoff
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Specializing one coefficient of an original normal row. The other
rows cut out a vector five-space. On it the varying covector either gives
a genuine pencil, or its nonzero restrictions have the same kernel. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

def integralCubicFrameOn (F : Poly K n) (U : Submodule K (Vec K n)) : Prop :=
  ∃ J : Vec K 4 →ₗ[K] Vec K n, Function.Injective J ∧ LinearMap.range J = U ∧
    geoForm 3 (linearPullback J F)

theorem integralCubicFrame_rank {F : Poly K n} {U : Submodule K (Vec K n)}
    (good : integralCubicFrameOn F U) : finrank K U = 4 := by
  obtain ⟨J,inj,rfl,_⟩ := good
  exact (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun K)

theorem integralCubicFrame_columns {F : Poly K n} {U : Submodule K (Vec K n)}
    (good : integralCubicFrameOn F U) :
    ∃ b : Fin 4 → Vec K n, Submodule.span K (Set.range b) = U ∧ geoForm 3 (restricted F b) := by
  obtain ⟨J,_,rfl,geo⟩ := good
  refine ⟨J.toMatrix'.col,?_,?_⟩
  · rw [← Matrix.range_mulVecLin,LinearMap.mulVecLin_toMatrix']
  · have eq : restricted F J.toMatrix'.col = linearPullback J F := rfl
    exact eq ▸ geo

private theorem framedPullback [CharZero K] {F : Poly K n} {U : Submodule K (Vec K n)}
    (good : integralCubicFrameOn F U) (J : Vec K 4 →ₗ[K] Vec K n) (inj : Function.Injective J)
    (image : LinearMap.range J = U) : geoForm 3 (linearPullback J F) := by
  obtain ⟨L,_,im,geo⟩ := good
  obtain ⟨r,hr⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (x) : r (J x) = x := DFunLike.congr_fun hr x
  have same : LinearMap.range L = LinearMap.range J := im.trans image.symm
  let q := r.comp L
  have jq (x) : J (q x) = L x := by
    obtain ⟨v,hv⟩ := (same ▸ LinearMap.mem_range_self L x : L x ∈ LinearMap.range J)
    change J (r (L x)) = L x
    rw [← hv,back]
  apply surjectiveQuotient_geoForm q ?_ geo
  · intro x
    simp only [eval_linearPullback,jq]
  · intro x
    obtain ⟨v,hv⟩ := (same.symm ▸ LinearMap.mem_range_self J x : J x ∈ LinearMap.range L)
    exact ⟨v,inj ((jq v).trans hv)⟩

/-- Inside the fixed common kernel, the varying equation is f = t g. -/
def flagPencilKernel (H : Submodule K (Vec K n)) (f g : Vec K n →ₗ[K] K) (t : K) :=
  H ⊓ LinearMap.ker (f - t • g)

theorem mem_flagPencilKernel {H : Submodule K (Vec K n)} {f g : Vec K n →ₗ[K] K} {t : K} {x : Vec K n} :
    x ∈ flagPencilKernel H f g t ↔ x ∈ H ∧ f x = t*g x := by
  change (x ∈ H ∧ f x - t*g x = 0) ↔ _
  rw [sub_eq_zero]

/-- Coordinates on the five-space in which the two independent functionals
are exactly the first two coordinates. Their scale is preserved. -/
private theorem pencilCoordinates (H : Submodule K (Vec K n)) (rank : finrank K H = 5)
    (q : H →ₗ[K] Vec K 2) (onto : Function.Surjective q) :
    ∃ E : Vec K 5 ≃ₗ[K] H, ∀ z, q (E z) = ![z 0,z 1] := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (v) : q (s v) = v := DFunLike.congr_fun hs v
  have dim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,rank] at dim
  let : Module.Free K q.ker := Module.Free.of_divisionRing K (LinearMap.ker q)
  let b := finBasisOfFinrankEq K q.ker (show finrank K q.ker = 3 by omega)
  let hd : Vec K 5 →ₗ[K] Vec K 2 := LinearMap.pi ![LinearMap.proj 0,LinearMap.proj 1]
  let tl : Vec K 5 →ₗ[K] Vec K 3 := LinearMap.pi fun i : Fin 3 ↦ LinearMap.proj i.succ.succ
  let L := s.comp hd + q.ker.subtype.comp (b.equivFun.symm.toLinearMap.comp tl)
  have head (z : Vec K 5) : hd z = ![z 0,z 1] := by
    funext i; fin_cases i <;> rfl
  have test (z : Vec K 5) : q (L z) = hd z := by
    change q (s (hd z) + (b.equivFun.symm (tl z) : H)) = _
    rw [map_add,right,LinearMap.mem_ker.mp (b.equivFun.symm (tl z)).property,add_zero]
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h : hd z = 0 := (test z).symm.trans (hz ▸ map_zero q)
    change s (hd z) + (b.equivFun.symm (tl z) : H) = 0 at hz
    rw [h,map_zero,zero_add] at hz
    have u : tl z = 0 := b.equivFun.symm.map_eq_zero_iff.mp (Subtype.ext hz)
    funext i
    cases i using Fin.cases with
    | zero => exact congrFun h 0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact congrFun h 1
      | succ i => exact congrFun u i
  have sur : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K (Vec K 5) = finrank K H by rw [rank,finrank_fin_fun])).mp inj
  exact ⟨LinearEquiv.ofBijective L ⟨inj,sur⟩,fun z ↦ (test z).trans (head z)⟩

private theorem pencilCoordinates_range (H : Submodule K (Vec K n)) (f g : Vec K n →ₗ[K] K)
    (E : Vec K 5 ≃ₗ[K] H) (fst : ∀ z, g (E z) = z 0) (snd : ∀ z, f (E z) = z 1) (t : K) :
    LinearMap.range ((H.subtype.comp E.toLinearMap).comp (cubicFlagPencil t)) = flagPencilKernel H f g t := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    let z := cubicFlagPencil t y
    apply mem_flagPencilKernel.mpr
    exact ⟨(E z).property,(snd z).trans (((cubicFlagPencil_range t z).mp ⟨y,rfl⟩).trans (congrArg (t*·) (fst z).symm))⟩
  · intro hx
    obtain ⟨h,eq⟩ := mem_flagPencilKernel.mp hx
    let v : H := ⟨x,h⟩
    obtain ⟨z,hz⟩ := E.surjective v
    have ex : (E z : Vec K n) = x := congrArg Subtype.val hz
    obtain ⟨y,hy⟩ := (cubicFlagPencil_range t z).mpr (by rw [← fst z,← snd z,ex,eq])
    exact ⟨y,by change (E (cubicFlagPencil t y) : Vec K n) = x; rwa [hy]⟩

private theorem pencilMap_injective (t : K) : Function.Injective (cubicFlagPencil t) := by
  intro v w eq
  rw [cubicFlagPencil_apply,cubicFlagPencil_apply] at eq
  funext i; cases i using Fin.cases with
  | zero => exact congrFun eq 0
  | succ i => exact congrFun eq i.succ.succ

private theorem pullback_pencil [CharZero K] (L : Vec K 5 →ₗ[K] Vec K n) (F : Poly K n) (t : K) :
    linearPullback (L.comp (cubicFlagPencil t)) F = linearPullback (cubicFlagPencil t) (linearPullback L F) :=
  MvPolynomial.funext fun x ↦ by simp only [eval_linearPullback,LinearMap.comp_apply]

/-- A parameter from a fixed grid suffices for a pencil of original
normal rows. This includes proportional and zero directions on H. -/
theorem flagNormalPencil_bounded :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (F : Poly K n), F.IsHomogeneous 3 →
      ∀ (H : Submodule K (Vec K n)), finrank K H = 5 → ∀ (f g : Vec K n →ₗ[K] K) (t₀ : K),
      integralCubicFrameOn F (flagPencilKernel H f g t₀) →
      ∃ a : Fin (D+1), integralCubicFrameOn F (flagPencilKernel H f g (a.val:K)) := by
  classical
  obtain ⟨D,grid⟩ := cubicFlagPencil_of_groundMember
  refine ⟨D+1,?_⟩
  intro K _ _ n F hom H rank f g t₀ good
  let U := flagPencilKernel H f g t₀
  have dim : finrank K U = 4 := integralCubicFrame_rank good
  obtain ⟨c,hc,out⟩ : ∃ c ∈ H, c ∉ U := by
    by_contra! le
    have := Submodule.finrank_mono (show H ≤ U from le)
    omega
  have ne : f c - t₀*g c ≠ 0 := fun z ↦ out (mem_flagPencilKernel.mpr ⟨hc,sub_eq_zero.mp z⟩)
  by_cases move : ∃ u ∈ U, g u ≠ 0
  · obtain ⟨u,hu,nu⟩ := move
    obtain ⟨uh,fu⟩ := mem_flagPencilKernel.mp hu
    let q : H →ₗ[K] Vec K 2 := LinearMap.pi ![g.comp H.subtype,f.comp H.subtype]
    have onto : Function.Surjective q := by
      intro v
      let b := (v 1-t₀*v 0)/(f c-t₀*g c)
      let a := (v 0-b*g c)/(g u)
      use a • (⟨u,uh⟩ : H) + b • (⟨c,hc⟩ : H)
      have first : a*g u + b*g c = v 0 := by dsimp only [a]; field_simp; ring
      have second : b*(f c-t₀*g c) = v 1-t₀*v 0 := div_mul_cancel₀ _ ne
      funext i
      fin_cases i
      · change g (a • u+b • c) = v 0
        simpa only [map_smul,map_add,smul_eq_mul] using first
      · change f (a • u+b • c) = v 1
        simp only [map_add,map_smul,smul_eq_mul,fu]
        linear_combination t₀ * first + second
    obtain ⟨E,coords⟩ := pencilCoordinates H rank q onto
    have h₀ (z) : g (E z) = z 0 := congrFun (coords z) 0
    have h₁ (z) : f (E z) = z 1 := congrFun (coords z) 1
    let L := H.subtype.comp E.toLinearMap
    have inj : Function.Injective L := H.subtype_injective.comp E.injective
    have image := pencilCoordinates_range H f g E h₀ h₁
    have original := framedPullback good (L.comp (cubicFlagPencil t₀))
      (inj.comp (pencilMap_injective t₀)) (image t₀)
    rw [pullback_pencil] at original
    obtain ⟨a,hit⟩ := grid K (linearPullback L F) (homogeneous_linearPullback L hom) ⟨t₀,original⟩
    exact ⟨⟨a.val,by omega⟩,L.comp (cubicFlagPencil (a.val:K)),inj.comp (pencilMap_injective _),
      image _,(pullback_pencil L F _).symm ▸ hit⟩
  · push Not at move
    obtain ⟨a,miss⟩ : ∃ a : Fin (D+1+1), f c ≠ (a.val:K)*g c := by
      by_cases z : f c = 0
      · refine ⟨⟨1,by omega⟩,?_⟩
        intro eq
        have gc : g c = 0 := by simpa only [Nat.cast_one,one_mul,z] using eq.symm
        exact ne (by rw [z,gc,mul_zero,sub_zero])
      · exact ⟨0,by simpa using z⟩
    let W := flagPencilKernel H f g (a.val:K)
    have le : U ≤ W := by
      intro x hx
      obtain ⟨xh,fx⟩ := mem_flagPencilKernel.mp hx
      exact mem_flagPencilKernel.mpr ⟨xh,by rw [fx,move x hx,mul_zero,mul_zero]⟩
    have lt : W < H := lt_of_le_of_ne inf_le_left (fun eq ↦
      miss ((mem_flagPencilKernel.mp (eq.symm ▸ hc : c ∈ W)).2))
    have bound := Submodule.finrank_lt_finrank_of_lt lt
    have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
    refine ⟨a,?_⟩
    change integralCubicFrameOn F W
    rw [← eq]; exact good

end DimensionGrowth
