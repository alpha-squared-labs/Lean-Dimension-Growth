/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalDirections
public import DimensionGrowth.Sharp.RegularClusters
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ConjugateRadicalDirections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

private theorem minorTwo {k : Type} [Field k] {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {p : Vec k n} (rank : 2 ≤ (hessian F p).rank) :
    ∃ P : Poly k n, P.totalDegree ≤ 2 ∧ eval p P ≠ 0 ∧ ∀ v, eval v P ≠ 0 → 2 ≤ (hessian F v).rank := by
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  let M := Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F)
  have ev (v) : eval v M.det = ((hessian F v).submatrix a b).det := (eval v).map_det _
  have deg : M.det.totalDegree ≤ 2 := (totalDegree_det_le (M:=M) (d:=1)
    (fun i j ↦ (show (pderiv (a i) (pderiv (b j) F)).IsHomogeneous 1 from
      (show (pderiv (b j) F).IsHomogeneous 2 from hom.pderiv).pderiv).totalDegree_le)).trans (by decide)
  exact ⟨M.det,deg,fun h ↦ minor ((ev p).symm.trans h),fun v h ↦ (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,(ev v) ▸ h⟩⟩



open SharpNear

def nullAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (p : Vec K n) :=
  (∃ v ∈ space D S R p, 2 ≤ (hessian F v).rank) ∧ ∀ v ∈ space D S R p, hessian F p *ᵥ v = 0

theorem pairZero {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} {D : Submodule K (Vec K n)} (hom : F.IsHomogeneous 3) (sing : (D:Set _) ⊆ singularCone F)
    {h x : Vec K n} (hh : h ∈ D) (hx : x ∈ D) : hessian F h *ᵥ x = 0 := by
  have grad (w : Vec K n) (mem : w∈D) : gradientAt F w=0 := funext (sing mem).2
  simpa only [grad (h+x) (D.add_mem hh hx),grad h hh,grad x hx,zero_add,add_zero] using
    (cubicGradient_add hom h x).symm

theorem nullTag (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R B : ℝ),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 1 ≤ R → S ⊆ zeroBox F B →
      ∀ p ∈ S, nullAt F D S R p → ∃ (tag : Vec K n → Fin 3) (f : Vec K n → Vec K n),
        Function.Injective (fun x ↦ (tag x,f x)) ∧ ∀ x ∈ group D S R p,
          f x ∈ D ∧ f x ∈ integralBox K n (c*R) ∧ 2 ≤ (hessian F (f x)).rank ∧ hessian F (f x) *ᵥ p = 0 := by
  classical
  obtain ⟨c,hc,openDir⟩ := shortFibre_openDirections K n 2
  refine ⟨c,hc,?_⟩
  rintro F D S R B hom singular hr box p hp ⟨⟨v,hv,rank⟩,null⟩
  let Y := group D S R p
  let X := (fun x ↦ x-p) '' Y
  have here : 0 ∈ X := ⟨p,centreMem hr D hp,sub_self _⟩
  have width : X ⊆ integralBox K n R := by rintro _ ⟨x,hx,rfl⟩; exact hx.2.2
  have same : originalDifferenceSpan X 0 = space D S R p := by
    have eq : {x ∈ Y | D.mkQ x = D.mkQ p} = Y := by
      ext x
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,(Submodule.Quotient.eq D).mpr h.2.1⟩⟩
    change originalDifferenceSpan X 0 = originalDifferenceSpan {x ∈ Y | D.mkQ x = D.mkQ p} p
    rw [eq]
    simp [originalDifferenceSpan,X]
  obtain ⟨P,deg,hit,witness⟩ := minorTwo hom rank
  obtain ⟨tag,f,inj,fit⟩ := openDir X 0 R here hr width P deg ⟨v,same.symm ▸ hv,hit⟩
  refine ⟨fun x ↦ tag (x-p),fun x ↦ f (x-p),fun x y h ↦ sub_left_inj.mp (inj h),?_⟩
  intro x hx
  obtain ⟨mem,short,val⟩ := fit (x-p) ⟨x,hx,rfl⟩
  rw [same] at mem

  exact ⟨spaceSub D S R p mem,short,witness _ val,(cubicHessian_mul_swap hom _ _).trans (null _ mem)⟩

def nullGroups {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (D : Submodule K (Vec K n)) (S T : Set (Vec K n)) (R : ℝ) :=
  {x | ∃ p ∈ T, nullAt F D S R p ∧ x ∈ group D S R p}

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpNear SharpKernel

def Claim.sharpNullClusters : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    ∃ c ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n))
      (S T : Set (Vec K n)) (B : ℝ),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 2 ≤ B → S ⊆ zeroBox F B → T ⊆ S →
      let R := B^(1-ρ)
      separated D R T → (∀ x ∈ S, x ∉ exceptional F (integralBoxSpan D (c*R)) B) →
      CardBound (nullGroups F D S T R) (C*B^((n:ℝ)-2))

theorem Result.sharpNullClusters : Claim.sharpNullClusters := by
  classical
  intro K _ _ n ρ hρ small
  let η := ρ/2
  have he : 0 < η := by unfold η; linarith
  obtain ⟨c,hc,encode⟩ := nullTag K n
  obtain ⟨a,ha,images⟩ := smallRadical_linearTraceImage latticeMinima K n η he
  have cp := zero_lt_one.trans_le hc
  have dc := diffPos K n
  have pc := packPos K n
  refine ⟨c,hc,diffConst K n*c^n*a*packConst K n*3,by positivity,?_⟩
  intro F D S T B hom sing hb box sub R sep good
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have hr : 1 ≤ R := Real.one_le_rpow one (by linarith)
  have rp := zero_lt_one.trans_le hr
  have le : R ≤ B := by simpa using (Real.rpow_le_rpow_of_exponent_le one (by linarith : 1-ρ ≤ (1:ℝ)))
  let U := integralBoxSpan D (c*R)
  let j := finrank K U
  let J := planeHeight U
  have jp : 0 < J := Height.mulHeight_pos _
  have toD : U ≤ D := integralBoxSpan_le .. 
  have slim : thin U (j-1) S := thinOfPolar hom (fun _ h ↦ sing (toD h)) box good
  let Z := {p ∈ T | nullAt F D S R p}
  have code (p : Z) := encode F D S R B hom sing hr box p (sub p.property.1) p.property.2
  choose tag f inj fit using code
  let H := {h ∈ (D : Set _) ∩ integralBox K n (c*R) | 2 ≤ (hessian F h).rank}
  have num : CardBound H ((diffConst K n*c^n)*(R^j/J)) := by
    apply ((shortCount D (one_le_mul_of_one_le_of_one_le hc hr)).subset (S:=H) (fun _ h ↦ h.1)).weaken
    change diffConst K n*((c*R)^j/J) ≤ _
    rw [mul_pow,mul_div_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc (U.finrank_le.trans_eq (finrank_fin_fun K))) dc.le) (by positivity)
  let piece (h : H) := {x | ∃ p : Z, x ∈ group D S R p.val ∧ f p x=h.val}
  let E := a*J*B^((n:ℝ)-j-2+η)
  have ep : 0 < E := by unfold E; positivity
  have count (h : H) : CardBound (piece h) (E*(packConst K n*(B/R)^(j-1))*3) := by
    let Q := {p ∈ T | hessian F h.val *ᵥ p=0}
    have inner : Q ⊆ T := fun _ hp ↦ hp.1

    let V := (hessian F h.val).mulVecLin.ker
    have vs : U ≤ V := fun _ hv ↦ pairZero hom sing h.property.1.1 (toD hv)
    have vd : finrank K V+2 ≤ n := by
      have eq := (hessian F h.val).mulVecLin.finrank_range_add_finrank_ker
      rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at eq
      have high := h.property.2
      dsimp [V]
      omega
    have cols : CardBound (U.mkQ '' Q) E :=
      (images U V B vs vd hb).subset (Set.image_mono (fun _ hx ↦ ⟨hx.2,(box (sub hx.1)).1⟩))
    have numQ := countByImage rp le (fun _ hx ↦ (box hx).1) slim toD (inner.trans sub)
      (fun x hx y hy ↦ sep x (inner hx) y (inner hy)) cols
    let part (q : Q) := {x | ∃ p : Z, p.val=q.val ∧ x ∈ group D S R p.val ∧ f p x=h.val}
    refine cardBound_of_set_cover numQ (piece h) part ?_ (by norm_num) ?_
    · rintro x ⟨p,hx,eq⟩
      have vanish := (fit p x hx).2.2.2
      rw [eq] at vanish
      exact ⟨⟨p,p.property.1,vanish⟩,p,rfl,hx,eq⟩
    intro q
    let cell (i : Fin 3) := {x | ∃ p : Z, p.val=q.val ∧ x ∈ group D S R p.val ∧ f p x=h.val ∧ tag p x=i}
    have bound (i : Fin 3) : CardBound (cell i) 1 := by
      have unique : (cell i).Subsingleton := by
        rintro x ⟨p,pq,hx,xe,xt⟩ y ⟨r,rq,hy,ye,yt⟩
        obtain rfl : r=p := Subtype.ext (rq.trans pq.symm)
        exact inj _ (Prod.ext (xt.trans yt.symm) (xe.trans ye.symm))
      exact ⟨unique.finite,by exact_mod_cast (Set.ncard_le_one unique.finite).mpr unique⟩
    have all := cardBound_of_finite_cover (part q) cell (by
      rintro x ⟨p,pq,hx,eq⟩
      exact ⟨tag p x,p,pq,hx,eq,rfl⟩) bound
    norm_num at all
    exact all
  by_cases pos : 1 ≤ j
  · have budget := (sharpNeighbourBudget n 0 B ρ η 1 one he (by dsimp [η]; linarith) (by norm_num)).2 j pos J jp
    have all := cardBound_of_set_cover num (nullGroups F D S T R) piece (by
      rintro x ⟨p,pt,reg,hx⟩
      let z : Z := ⟨p,pt,reg⟩
      have ⟨hd,hw,hg,_⟩ := fit z x hx
      exact ⟨⟨f z x,⟨hd,hw⟩,hg⟩,z,hx,rfl⟩) (by positivity) count
    apply all.weaken
    apply le_trans _ (mul_le_mul_of_nonneg_left budget
      (by positivity : 0 ≤ diffConst K n*c^n*a*packConst K n*3))
    exact le_of_eq (by unfold E; ring)
  have bot : U = ⊥ := Submodule.finrank_eq_zero.mp (show finrank K U=0 by change j=0; omega)
  have empty : nullGroups F D S T R = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨p,pt,reg,hx⟩
    let z : Z := ⟨p,pt,reg⟩
    have ⟨hd,hw,hg,_⟩ := fit z x hx
    have hz : f z x ∈ U := Submodule.subset_span ⟨hd,hw⟩
    rw [bot,Submodule.mem_bot] at hz
    rw [hz] at hg
    rw [←cubicHessianMap_apply hom,map_zero,Matrix.rank_zero] at hg
    omega
  rw [empty]
  exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩

end DimensionGrowth
