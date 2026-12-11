/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCoordinateFibreCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! Erasing a set of original free coordinates retains the entire complementary
tuple, even when the four normal forms mix all the complementary coordinates.
Differences within those fibres compare directly with one ground-field cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Set the coordinates indexed by `s` to zero. -/
@[expose] def eraseSegreCoordinates (k : Type) [Field k] {n : ℕ} (s : Finset (Fin n)) :
    Vec k n →ₗ[k] Vec k n where
  toFun x i := if i ∈ s then 0 else x i
  map_add' x y := by funext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' t x := by funext i; by_cases h : i ∈ s <;> simp [h]

/-- The selected original coordinates leave the four normal forms fixed and
their variations enter the free outputs in the geometric presentation. -/
structure SegreFreeCoordinateFrame {K : Type} [Field K] {n : ℕ} (F : Poly K n) where
  indices : Finset (Fin n)
  frame : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)
  onto : Function.Surjective frame
  residual : Poly (Alg K) 4
  values : ∀ x, eval x (geometric F) =
    dot (frame x).1 (segreFourValues (frame x).2) + eval (frame x).2 residual
  normal : ∀ x, (frame (eraseSegreCoordinates (Alg K) indices x)).2 = (frame x).2

namespace SegreFreeCoordinateFrame
variable {K : Type} [Field K] {n : ℕ} {F : Poly K n}
private abbrev keep (D : SegreFreeCoordinateFrame F) := eraseSegreCoordinates K D.indices
private abbrev geomKeep (D : SegreFreeCoordinateFrame F) := eraseSegreCoordinates (Alg K) D.indices

@[expose] def pure (D : SegreFreeCoordinateFrame F) : Poly K n := F - linearPullback (eraseSegreCoordinates K D.indices) F

/-- The actual four-output variation supplied by the selected coordinates. -/
@[expose] def freeMap (D : SegreFreeCoordinateFrame F) : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 4 :=
  ((LinearMap.fst (Alg K) _ _).comp D.frame).comp (LinearMap.id - eraseSegreCoordinates (Alg K) D.indices)

private theorem twice {k : Type} [Field k] (s : Finset (Fin n)) (x : Vec k n) :
    eraseSegreCoordinates k s (eraseSegreCoordinates k s x) = eraseSegreCoordinates k s x := by
  funext i
  by_cases h : i ∈ s <;> simp [eraseSegreCoordinates,h]

private theorem geomPure (D : SegreFreeCoordinateFrame F) (x : Vec (Alg K) n) :
    eval x (geometric D.pure) =
      dot (D.frame (x - D.geomKeep x)).1 (segreFourValues (D.frame x).2) := by
  have base : (D.keep.toMatrix'.map (algebraMap K (Alg K))).mulVecLin = D.geomKeep := by
    apply LinearMap.toMatrix'.injective
    rw [Matrix.toMatrix'_mulVecLin]
    ext i j
    by_cases h : i ∈ D.indices <;>
      simp [eraseSegreCoordinates,LinearMap.toMatrix'_apply,h,Pi.single_apply]
  have form : geometric D.pure = geometric F - linearPullback D.geomKeep (geometric F) := by
    change map (algebraMap K (Alg K)) (_-_) = _
    rw [map_sub,linearPullback_baseChange,base]
    rfl
  rw [form,map_sub,eval_linearPullback,D.values,D.values,D.normal,map_sub,Prod.fst_sub]
  change _ = (_-_) ⬝ᵥ _
  rw [sub_dotProduct]
  simp only [dot,dotProduct]
  ring

theorem pure_eval (D : SegreFreeCoordinateFrame F) (x : Vec (Alg K) n) :
    eval x (geometric D.pure) = dot (D.freeMap x) (segreFourValues (D.frame x).2) := D.geomPure x

/-- The pure comparison retains precisely the image of the selected free
variations and four independent normal variables. -/
theorem pure_rangeModel (D : SegreFreeCoordinateFrame F) :
    presents (geometric D.pure)
      (fun z : D.freeMap.range × Vec (Alg K) 4 ↦ dot z.1.val (segreFourValues z.2)) := by
  let N := (LinearMap.snd (Alg K) _ _).comp D.frame
  refine ⟨D.freeMap.rangeRestrict.prod N,?_,fun x ↦ D.geomPure x⟩
  rintro ⟨a,t⟩
  obtain ⟨x,hx⟩ := D.onto (0,t)
  obtain ⟨y,hy⟩ := a.property
  change (D.frame (y-D.geomKeep y)).1 = a.val at hy
  let z := D.geomKeep x + (y - D.geomKeep y)
  have kz : D.geomKeep z = D.geomKeep x := by simp [z,map_add,map_sub,twice]
  refine ⟨z,Prod.ext (Subtype.ext ?_) ?_⟩
  · change (D.frame (z-D.geomKeep z)).1 = a.val
    rw [kz,show z-D.geomKeep x=y-D.geomKeep y by dsimp [z]; abel,hy]
  · change (D.frame z).2 = t
    rw [←D.normal z,kz,D.normal,hx]

theorem pure_model (D : SegreFreeCoordinateFrame F) (full : Function.Surjective D.freeMap) :
    presents (geometric D.pure) (fun z : Vec (Alg K) 4 × Vec (Alg K) 4 ↦
      dot z.1 (segreFourValues z.2)) := by
  obtain ⟨L,onto,form⟩ := D.pure_rangeModel
  let M := D.freeMap.range.subtype.prodMap (LinearMap.id (R := Alg K) (M := Vec (Alg K) 4))
  refine ⟨M.comp L,?_,form⟩
  rintro ⟨a,t⟩
  obtain ⟨y,hy⟩ := full a
  obtain ⟨x,hx⟩ := onto (⟨a,y,hy⟩,t)
  exact ⟨x,by rw [LinearMap.comp_apply,hx]; rfl⟩

theorem pure_effective_le [CharZero K] (D : SegreFreeCoordinateFrame F) :
    effective D.pure ≤ finrank (Alg K) D.freeMap.range + 4 := by
  have h := effective_le_presentation D.pure_rangeModel
  rwa [Module.finrank_prod,finrank_fin_fun,geometric,effective_baseChange] at h

private theorem translate (D : SegreFreeCoordinateFrame F) {x y : Vec K n}
    (same : D.keep x = D.keep y) (hx : eval x F = 0) (hy : eval y F = 0) :
    eval (x-y+D.keep x) D.pure = 0 := by
  let φ := algebraMap K (Alg K)
  let a := extendVec φ x
  let b := extendVec φ y
  have comm (v : Vec K n) : extendVec φ (D.keep v) = D.geomKeep (extendVec φ v) := by
    funext i
    by_cases h : i ∈ D.indices <;> simp [eraseSegreCoordinates,extendVec,h]
  have kept : D.geomKeep a = D.geomKeep b := (comm x).symm.trans ((congrArg (extendVec φ) same).trans (comm y))
  have norm : (D.frame a).2 = (D.frame b).2 :=
    (D.normal a).symm.trans ((congrArg (fun v ↦ (D.frame v).2) kept).trans (D.normal b))
  let z := a-b+D.geomKeep a
  have kz : D.geomKeep z = D.geomKeep a := by simp [z,map_add,map_sub,kept,twice]
  have nz : (D.frame z).2 = (D.frame a).2 := (D.normal z).symm.trans (kz ▸ D.normal a)
  have diff : eval a (geometric F) - eval b (geometric F) = 0 := by
    change eval (φ ∘ x) (map φ F) - eval (φ ∘ y) (map φ F) = 0
    rw [←MvPolynomial.map_eval φ x F,←MvPolynomial.map_eval φ y F,hx,hy,sub_self]
  rw [D.values,D.values,←norm] at diff
  apply φ.injective
  rw [map_zero,MvPolynomial.map_eval]
  have coords : extendVec φ (x-y+D.keep x) = z := by
    rw [show z=a-b+D.geomKeep a from rfl,←comm x]
    funext i; simp [extendVec,a,b]
  change eval (extendVec φ (x-y+D.keep x)) (geometric D.pure) = 0
  rw [coords,D.geomPure,nz,kz,show z-D.geomKeep a=a-b by dsimp [z]; abel,map_sub,Prod.fst_sub]
  change (_-_) ⬝ᵥ _ = 0
  rw [sub_dotProduct]
  change _ ⬝ᵥ _ + _ - (_ ⬝ᵥ _ + _) = 0 at diff
  linear_combination diff

/-- Only the selected coordinates are differenced. All complementary entries
of the image are precisely the original entries. -/
theorem exists_zeroBox_injection [NumberField K] (D : SegreFreeCoordinateFrame F) {B : ℝ} (big : 1 ≤ B) :
    ∃ f : zeroBox F B → Vec K n, Function.Injective f ∧
      ∀ x, f x ∈ zeroBox D.pure ((2:ℝ)^finrank ℚ K*B) ∧
        eraseSegreCoordinates K D.indices (f x) = eraseSegreCoordinates K D.indices x.val := by
  classical
  let S := zeroBox F B
  let key (x : S) := D.keep x.val
  let root (t : Set.range key) : S := t.property.choose
  let centre (x : S) := root ⟨key x,Set.mem_range_self x⟩
  have matchKey (x : S) : D.keep (centre x).val = key x := (Set.mem_range_self x : key x∈Set.range key).choose_spec
  let image (x : S) := x.val - (centre x).val + D.keep x.val
  have keyImage (x : S) : D.keep (image x) = key x := by
    simp only [image,map_add,map_sub,twice,matchKey,key,sub_self,zero_add]
  have inj : Function.Injective image := by
    intro x y eq
    have same := (keyImage x).symm.trans ((congrArg D.keep eq).trans (keyImage y))
    have cent : centre x = centre y := congrArg root (Subtype.ext same)
    apply Subtype.ext
    change x.val - (centre x).val + key x = y.val - (centre y).val + key y at eq
    rw [cent,same] at eq
    exact sub_left_inj.mp (add_right_cancel eq)
  let R := (2:ℝ)^finrank ℚ K
  have one : 1 ≤ R := one_le_pow₀ (by norm_num)
  have inside (x : S) : image x ∈ zeroBox D.pure (R*B) := by
    have diff := integralDifference_mem (zero_le_one.trans big) x.property.1 (centre x).property.1
    have bound (i) : integralWidth (image x i) (R*B) := by
      by_cases h : i ∈ D.indices
      · have eq : image x i = (x.val-(centre x).val) i := by simp [image,eraseSegreCoordinates,h]
        exact eq ▸ ⟨diff.1 i,diff.2 i⟩
      · have eq := congrFun (matchKey x) i
        simp only [eraseSegreCoordinates,LinearMap.coe_mk,AddHom.coe_mk,key,h,ite_false] at eq
        have fixed : image x i = x.val i := by simp [image,eraseSegreCoordinates,h,eq]
        exact fixed ▸ ⟨x.property.1.1 i,fun v ↦ (x.property.1.2 i v).trans
          (le_mul_of_one_le_left (zero_le_one.trans big) one)⟩
    exact ⟨⟨fun i ↦ (bound i).1,fun i ↦ (bound i).2⟩,D.translate (matchKey x).symm x.property.2 (centre x).property.2⟩
  exact ⟨image,inj,fun x ↦ ⟨inside x,keyImage x⟩⟩

theorem zeroBox_le_pure [NumberField K] (D : SegreFreeCoordinateFrame F) {B : ℝ} (big : 1 ≤ B) :
    (zeroBox F B).ncard ≤ (zeroBox D.pure ((2:ℝ)^finrank ℚ K*B)).ncard := by
  obtain ⟨f,inj,inside⟩ := D.exists_zeroBox_injection big
  have h := Set.ncard_le_ncard_of_injOn f (s := (Set.univ : Set (zeroBox F B)))
    (fun x _ ↦ (inside x).1) inj.injOn (zeroBox_finite D.pure _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) big))
  simpa only [Set.ncard_univ,Nat.card_coe_set_eq] using h

end SegreFreeCoordinateFrame

/-- Transfer a projective exponent from the pure comparison, with the
constant chosen before the equation and the coordinate subset. -/
private theorem freeCoordinateProjectiveTransfer (K : Type) [Field K] [NumberField K] (n : ℕ) [Nonempty (Fin n)]
    (u : ℝ) (hu : 2 ≤ u) (S : ∀ F : Poly K n,SegreFreeCoordinateFrame F → Prop)
    (c : ℝ) (pos : 0 < c)
    (count : ∀ (F : Poly K n) (D : SegreFreeCoordinateFrame F), geoForm 3 F → S F D →
      ∀ T ≥ (2:ℝ),CardBound (atHeight (hypersurface D.pure) T) (c*T^u)) :
    ∃ C > (0:ℝ),∀ (F : Poly K n),geoForm 3 F → ∀ B ≥ (2:ℝ),(∃ D,S F D) →
      CardBound (atHeight (hypersurface F) B) (C*B^u) := by
  obtain ⟨d,dp,cone⟩ := sharpConeBox_of_projectiveCount K n u c hu pos
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1 ≤ R := one_le_pow₀ (by norm_num)
  have rm := one_le_mul_of_one_le_of_one_le ro mo
  refine ⟨d*(R*m)^u,mul_pos dp (Real.rpow_pos_of_pos (zero_lt_one.trans_le rm) _),?_⟩
  rintro F geo B two ⟨D,hD⟩
  have big : 1 ≤ B := by linarith
  have width := one_le_mul_of_one_le_of_one_le mo big
  have hom : D.pure.IsHomogeneous 3 := geo.1.sub (homogeneous_linearPullback _ geo.1)
  have lim := cone D.pure 3 hom (count F D geo hD) (R*(m*B)) (one_le_mul_of_one_le_of_one_le ro width)
  have original := transfer F geo.1 B big
  rw [show linearPullback idCoord.toLinearMap F = F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at original
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (original.trans (D.zeroBox_le_pure width))).trans (lim.2.trans_eq ?_)⟩
  rw [←mul_assoc R m B,Real.mul_rpow (zero_le_one.trans rm) (zero_le_one.trans big),mul_assoc]

/-- Over any fixed number field the determinant estimate gives the sharp
projective bound for every residual cubic with four accessible free outputs. -/
theorem freeCoordinateSegreFibre_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n)
    (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    sharp K n (fun F _ ↦ ∃ D : SegreFreeCoordinateFrame F, Function.Surjective D.freeMap) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨c,pos,count⟩ := det
  have four : (4:ℝ) ≤ n := by exact_mod_cast hn
  apply freeCoordinateProjectiveTransfer K n ((n:ℝ)-2+0) (by linarith) _ c pos
  intro F D geo full T twoT
  have hom : D.pure.IsHomogeneous 3 := geo.1.sub (homogeneous_linearPullback _ geo.1)
  have form := D.pure_model full
  exact count D.pure ⟨hom,trilinearFour_irreducible (hom.map _) form⟩ T twoT (trilinearFour_determinantSection form)

/-- At ranks up to three the same coordinate differences have at most seven
effective variables. Any geometrically integral comparison is covered by the
independent small-base cone estimate, at every coefficient height. -/
theorem freeCoordinateSegreFibre_lowRank (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n)
    (low : withEpsilon K n (fun F _ ↦ effective F ≤ 7)) :
    withEpsilon K n (fun F _ ↦ ∃ D : SegreFreeCoordinateFrame F,
      finrank (Alg K) D.freeMap.range ≤ 3 ∧ Irreducible (geometric D.pure)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro ε ep
  obtain ⟨c,pos,count⟩ := low ε ep
  have four : (4:ℝ) ≤ n := by exact_mod_cast hn
  apply freeCoordinateProjectiveTransfer K n ((n:ℝ)-2+ε) (by linarith) _ c pos
  rintro F D geo ⟨rank,irr⟩ T twoT
  have hom : D.pure.IsHomogeneous 3 := geo.1.sub (homogeneous_linearPullback _ geo.1)
  exact count D.pure ⟨hom,irr⟩ T twoT (D.pure_effective_le.trans (by omega))

end DimensionGrowth
