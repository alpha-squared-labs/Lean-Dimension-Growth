/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryFlagColumns
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryBlockChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! An actual bounded integral section of the original number-field cubic
on which the recovered presentation is in adapted coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The integral section carries all effective directions of the original
cubic. A polynomial bound controls every entry in the original coordinates,
regardless of the height of the frame appearing in the supplied shape. -/
theorem largeTernary_boundedAdaptedSection (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 5≤n) :
    ∃ d ≥ (1:ℝ),∀ (W : ℝ),2≤W → ∀ (m : ℕ),6≤m → ∀ (F : Poly K n),geoForm 3 F →
      largeCoefficients F W → effective F=m+3 → ternaryBlock F m false →
      ∃ J : Matrix (Fin n) (Fin (m+3)) (𝓞 K),(∀ i j,integralWidth (J i j:K) (W^d)) ∧
        let G := linearPullback (J.map (algebraMap (𝓞 K) K)).mulVecLin F
        effective G=m+3 ∧ ∃ (M : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3),
          M.IsSymm ∧ M.det≠0 ∧ (∀ i,(B i).IsHomogeneous 2) ∧ c.IsHomogeneous 3 ∧
          2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) ∧
          ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun s ↦ eval s c) x t := by
  obtain ⟨d,hd,flag⟩ := largeTernary_integralFlag K n large
  obtain ⟨_,_,_,_,frames⟩ := largeTernary_rationalTangentFrame K n large
  refine ⟨d,hd,?_⟩
  intro W big m hm F geo widths eff shape
  obtain ⟨L,M,B,c,onto,sym,det,bh,ch,rk,form,_⟩ := frames m hm F geo shape
  obtain ⟨b,h,_,_,bs,hs,_⟩ := flag W big m hm F geo widths L onto M sym det B bh c ch rk form
  obtain ⟨U,V,j,A,E,free,bin,unit,smallU,smallV⟩ := largeTernary_adaptedFlagColumns L onto b h bs hs
  let w : Vec K n := Pi.single j 1
  let Y := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 3 ↦ K) 0).smulRight w+
    V.comp (LinearMap.funLeft K K (Fin.succ : Fin 2 → Fin 3))
  have Yval (t) : Y t=t 0 • w+V (Fin.tail t) := rfl
  let F₀ := LinearMap.funLeft K K (Fin.castAdd 3 : Fin m → Fin (m+3))
  let N := LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))
  let D := F₀.comp (L.comp Y)
  let T := N.comp (L.comp Y)
  let u := back (m:=m) (L w) 0
  have bt (t) : T t=t 0 • back (m:=m) (L w)+Fin.cons 0 (E (Fin.tail t)) := by
    change N (L (Y t))=_
    rw [Yval,map_add,map_smul,map_add,map_smul,show N (L (V (Fin.tail t)))=_ from bin _]
    rfl
  have y (t) : T t 0=u*t 0 := by rw [bt];simp [u,Pi.smul_apply,mul_comm]
  have br (s) : T (flagTailLift s)=flagTailLift (E s) := by
    have emb (v : Vec K 2) : flagTailLift v=Fin.cons 0 v := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [emb,emb,bt];simp
  let Z : Matrix (Fin n) (Fin (m+3)) K := Matrix.of fun a ↦
    Fin.append (U.toMatrix'.row a) (Fin.cons (w a) (V.toMatrix'.row a))
  have act (x t) : Z *ᵥ Fin.append x t=U x+Y t := by
    funext i
    change (∑ a,Z i a *Fin.append x t a)=_
    rw [Fin.sum_univ_add,Fin.sum_univ_succ,Yval,←U.toMatrix'_mulVec x,←V.toMatrix'_mulVec (Fin.tail t)]
    simp only [Z,Matrix.of_apply,Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.cons_succ,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.row_apply,mulVec,dotProduct,Fin.tail]
    ring
  have val (x t) : L (Z *ᵥ Fin.append x t)=Fin.append (A x+D t) (T t) := by
    rw [act,map_add,free]
    have cut : L (Y t)=Fin.append (D t) (T t) := Fin.append_castAdd_natAdd.symm
    rw [cut]
    ext i
    cases i using Fin.addCases <;> simp
  have bij : Function.Bijective (L.comp Z.mulVecLin) := by
    have inj : Function.Injective (L.comp Z.mulVecLin) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
      intro z empty
      let x := front (n:=3) z
      let t := back (m:=m) (n:=3) z
      have split : Fin.append x t=z := Fin.append_castAdd_natAdd
      have out : Fin.append (A x+D t) (T t)=0 := (val x t).symm.trans (split ▸ empty)
      have last : T t=0 := funext fun i ↦ (Fin.append_right _ _ i).symm.trans (congrFun out (i.natAdd m))
      have first : t 0=0 := (mul_eq_zero.mp ((y t).symm.trans (congrFun last 0))).resolve_left unit
      have binaryZero : E (Fin.tail t)=0 := funext fun i ↦ by
        have h := congrFun ((bt t).symm.trans last) i.succ
        simpa only [first,zero_smul,zero_add,Fin.cons_succ,Pi.zero_apply] using h
      have tz : t=0 := by
        rw [←Fin.cons_self_tail t,first,E.map_eq_zero_iff.mp binaryZero]
        exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      have xz : A x=0 := by
        rw [tz,map_zero,add_zero] at out
        exact funext fun i ↦ (Fin.append_left _ _ i).symm.trans (congrFun out (i.castAdd 3))
      rw [←split,tz,A.map_eq_zero_iff.mp xz]
      exact funext fun i ↦ Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..) i))
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  have wide : 1≤W^d := Real.one_le_rpow (by linarith) (zero_le_one.trans hd)
  have wz (i a) : integralWidth (Z i a) (W^d) := by
    cases a using Fin.addCases with
    | left a => simpa only [Z,Matrix.of_apply,Fin.append_left,Matrix.row_apply,LinearMap.toMatrix'_apply] using
        (show integralWidth (U (Pi.single a 1) i) (W^d) from ⟨(smallU a).1 i,(smallU a).2 i⟩)
    | right a =>
      cases a using Fin.cases with
      | zero =>
        change integralWidth (Fin.append _ _ (Fin.natAdd m (0:Fin 3))) _
        rw [Fin.append_right,Fin.cons_zero]
        by_cases ij : i=j <;> simp [w,ij,integralWidth,finrank_pos.ne',wide,zero_le_one.trans wide,isIntegral_one,isIntegral_zero]
      | succ a => simpa only [Z,Matrix.of_apply,Fin.append_right,Fin.cons_succ,Matrix.row_apply,LinearMap.toMatrix'_apply] using
          (show integralWidth (V (Pi.single a 1) i) (W^d) from ⟨(smallV a).1 i,(smallV a).2 i⟩)
  let J : Matrix (Fin n) (Fin (m+3)) (𝓞 K) := fun i a ↦ ⟨Z i a,(wz i a).1⟩
  refine ⟨J,wz,?_⟩
  let G := linearPullback Z.mulVecLin F
  change effective G=m+3 ∧ _
  have gh := homogeneous_linearPullback Z.mulVecLin geo.1
  have asForm (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun s ↦ eval s c) (A x+D t) (T t) := by
    rw [show G=_ from rfl,eval_linearPullback,form,show L (Z.mulVecLin (Fin.append x t))=_ from val x t]
    rw [show front (n:=3) (Fin.append (A x+D t) (T t))=A x+D t from funext (Fin.append_left _ _),
      show back (m:=m) (Fin.append (A x+D t) (T t))=T t from funext (Fin.append_right _ _)]
  let e := LinearEquiv.ofBijective _ bij
  let P := e.symm.toLinearMap.comp L
  have eq : F=linearPullback P G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,show G=_ from rfl,eval_linearPullback,form,form,
      show L (Z.mulVecLin (P x))=L x from e.apply_symm_apply _]
  exact ⟨(effective_le_variables G).antisymm (eff.symm.le.trans (eq ▸ effective_pullback_le_effective P G)),
    largeTernary_changeBlocks gh A D T E unit y br M sym det B bh c rk asForm⟩

end DimensionGrowth
