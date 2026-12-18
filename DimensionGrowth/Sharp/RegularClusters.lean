/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
public import DimensionGrowth.Sharp.PolarClusters
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ConjugateRadicalClassCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


open SharpNear

def regularGroups {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (D : Submodule K (Vec K n)) (S T : Set (Vec K n)) (R : ℝ) :=
  {x | ∃ p ∈ T, regularAt F D S R p ∧ x ∈ group D S R p}

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpNear SharpKernel

def Claim.sharpPolarClusters : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    ∃ c ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n))
      (S T : Set (Vec K n)) (B : ℝ),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 2 ≤ B → S ⊆ zeroBox F B → T ⊆ S →
      let R := B^(1-ρ)
      separated D R T → (∀ x ∈ S, x ∉ exceptional F (integralBoxSpan D (c*R)) B) →
      CardBound (regularGroups F D S T R) (C*B^((n:ℝ)-2))

theorem Result.sharpPolarClusters : Claim.sharpPolarClusters := by
  classical
  intro K _ _ n ρ hρ small
  let η := ρ/2
  have he : 0 < η := by unfold η; linarith
  obtain ⟨c,hc,encode⟩ := tagDirection K n
  obtain ⟨a,ha,images⟩ := smallRadical_integralPolarImage K n η he
  have cp := zero_lt_one.trans_le hc
  have dc := diffPos K n
  have pc := packPos K n
  refine ⟨c,hc,diffConst K n*c^n*a*packConst K n*4,by positivity,?_⟩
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
  let Z := {p ∈ T | regularAt F D S R p}
  have code (p : Z) := encode F D S R B hom sing hr box p (sub p.property.1) p.property.2
  choose tag f inj fit using code
  let H := {h ∈ (D : Set _) ∩ integralBox K n (c*R) | geoForm 2 (polar F h)}
  have num : CardBound H ((diffConst K n*c^n)*(R^j/J)) := by
    apply ((shortCount D (one_le_mul_of_one_le_of_one_le hc hr)).subset (S:=H) (fun _ h ↦ h.1)).weaken
    change diffConst K n*((c*R)^j/J) ≤ _
    rw [mul_pow,mul_div_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc (U.finrank_le.trans_eq (finrank_fin_fun K))) dc.le) (by positivity)
  let piece (h : H) := {x | ∃ p : Z, x ∈ group D S R p.val ∧ f p x=h.val}
  let E := a*J*B^((n:ℝ)-j-2+η)
  have ep : 0 < E := by unfold E; positivity
  have count (h : H) : CardBound (piece h) (E*(packConst K n*(B/R)^(j-1))*4) := by
    let Q := {p ∈ T | eval p (polar F h.val)=0}
    have inner : Q ⊆ T := fun _ hp ↦ hp.1
    have cols : CardBound (U.mkQ '' Q) E :=
      images F D U B T h.val hom sing toD h.property.1.1 h.property.2 hb (fun _ hx ↦ (box (sub hx)).1)
    have numQ := countByImage rp le (fun _ hx ↦ (box hx).1) slim toD (inner.trans sub)
      (fun x hx y hy ↦ sep x (inner hx) y (inner hy)) cols
    let part (q : Q) := {x | ∃ p : Z, p.val=q.val ∧ x ∈ group D S R p.val ∧ f p x=h.val}
    refine cardBound_of_set_cover numQ (piece h) part ?_ (by norm_num) ?_
    · rintro x ⟨p,hx,eq⟩
      have vanish := (fit p x hx).2.2.2
      rw [eq] at vanish
      exact ⟨⟨p,p.property.1,vanish⟩,p,rfl,hx,eq⟩
    intro q
    let cell (i : Fin 4) := {x | ∃ p : Z, p.val=q.val ∧ x ∈ group D S R p.val ∧ f p x=h.val ∧ tag p x=i}
    have bound (i : Fin 4) : CardBound (cell i) 1 := by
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
    have all := cardBound_of_set_cover num (regularGroups F D S T R) piece (by
      rintro x ⟨p,pt,reg,hx⟩
      let z : Z := ⟨p,pt,reg⟩
      have ⟨hd,hw,hg,_⟩ := fit z x hx
      exact ⟨⟨f z x,⟨hd,hw⟩,hg⟩,z,hx,rfl⟩) (by positivity) count
    apply all.weaken
    apply le_trans _ (mul_le_mul_of_nonneg_left budget
      (by positivity : 0 ≤ diffConst K n*c^n*a*packConst K n*4))
    exact le_of_eq (by unfold E; ring)
  have bot : U = ⊥ := Submodule.finrank_eq_zero.mp (show finrank K U=0 by change j=0; omega)
  have empty : regularGroups F D S T R = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨p,pt,reg,hx⟩
    let z : Z := ⟨p,pt,reg⟩
    have ⟨hd,hw,hg,_⟩ := fit z x hx
    have hz : f z x ∈ U := Submodule.subset_span ⟨hd,hw⟩
    rw [bot,Submodule.mem_bot] at hz
    rw [hz] at hg
    exact hg.2.ne_zero (by simp [polar,geometric])
  rw [empty]
  exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩

end DimensionGrowth
