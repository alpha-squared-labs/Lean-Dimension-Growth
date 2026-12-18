/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPolarCuts
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenLargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPolarCount
public import DimensionGrowth.Sharp.HighLocal
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FiveSpaceRegularPolarCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpKernel SharpNear

def Claim.sharpHighSpace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k : ℕ), 4 ≤ k → k ≤ 6 →
    ∃ M ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 10) (D : Submodule K (Vec K 10)) (B:ℝ),
      geoForm 3 F → singularCodim F 3 → effective F=8 → 2≤B → coeffHeight F ≤ B →
      shortFree F (M*B) → finrank K D=k → kernelSpace F ≤ D → (D:Set _) ⊆ singularCone F →
      planeHeight D ≤ B^(price k) → (∃ h∈D,3 ≤ (hessian F h).rank) →
      CardBound (zeroBox F B) (C*B^((10:ℝ)-2))

theorem Result.sharpHighSpace : Claim.sharpHighSpace := by
  classical
  intro K _ _ k hk lk
  let ρ := (1:ℝ)/200
  have hρ : 0 < ρ := by norm_num [ρ]
  have tiny : ρ ≤ 1 := by norm_num [ρ]
  obtain ⟨M,hM,a,ha,reg⟩ := sharpPolarClusters K 10 ρ hρ tiny
  obtain ⟨N,hN,j,hj,nil⟩ := sharpNullClusters K 10 ρ hρ tiny
  obtain ⟨b,hb,sectionBound⟩ := sectionCount K 10 (by decide)
  obtain ⟨c,hc,classes⟩ := smallRadical_quotientClasses K 10 (10-k)
  obtain ⟨d,hd,localCount⟩ := smallGroup K k hk
  obtain ⟨g,hg,polarCut⟩ := cubicQuadric_zeroBox K 10
  obtain ⟨f,hf,pol⟩ := polarCount K 10
  have pc := packPos K 10
  let L := c*d*packConst K 10
  have lp : 0 < L := by dsimp [L]; positivity
  have big := hM.trans (le_max_left M N)
  refine ⟨max M N,big,max b ((4*g+(f+f))+(a+(j+L))),hb.trans_le (le_max_left ..),?_⟩
  intro F D B geo cod eff two coeff free dim subV sing height high
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (le : r ≤ max M N*B) : shortFree F r :=
    fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans le⟩
  by_cases some : cheap F D B
  · obtain ⟨G,E,sub,inv,rank,small⟩ := some
    have total := sectionBound F G E B geo (notOne cod) two coeff
      (shrink (le_mul_of_one_le_left bp.le big)) inv rank small
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v (sub hu) (sub hv))
    exact total.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  let R := B^(1-ρ)
  have hr : 1 ≤ R := Real.one_le_rpow one (by linarith)
  have le : R ≤ B := by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le one (by linarith : 1-ρ ≤ (1:ℝ)))
  obtain ⟨E,card,proper,cut⟩ := sharpPencilCuts D geo.1 eff (by omega) subV sing high
  let bad := {p∈zeroBox F B | ∃ q∈E,eval p q=0}
  have outside : CardBound bad (4*(g*B^((10:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Poly K 10))) (a:=4)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset];exact_mod_cast card⟩ bad (fun q ↦ {p∈zeroBox F B | eval p q.val=0})
    · rintro p ⟨hp,q,hq,z⟩;exact ⟨⟨q,hq⟩,hp,z⟩
    · positivity
    · exact fun q ↦ polarCut F _ B geo (proper _ q.property).1 (proper _ q.property).2 one

  let trouble (t : ℝ) := exceptional F (integralBoxSpan D (t*R)) B
  have out (t : ℝ) (ht : t ≤ max M N) : CardBound (trouble t) (f*B^((10:ℝ)-2)) :=
    pol F D B (t*R) geo one (fun h _ w nz hv ↦ nz (shrink
      (mul_le_mul ht le (zero_le_one.trans hr) (zero_le_one.trans big)) h ⟨hv,w⟩))
  let S := {x ∈ zeroBox F B | (∀ q ∈ E, eval x q ≠ 0) ∧ x ∉ trouble M ∧ x ∉ trouble N}
  have box : S ⊆ zeroBox F B := fun _ h ↦ h.1
  have inside : S ⊆ integralBox K 10 B := fun _ h ↦ (box h).1
  have fin : S.Finite := (translatedBox_minima (⊤ : Submodule K (Vec K 10)) 0 B one).1.subset
    fun _ h ↦ ⟨show _ ∈ (⊤ : Submodule K (Vec K 10)) from Submodule.mem_top,inside h⟩
  obtain ⟨T,ts,sep,cover⟩ := centres D S R fin

  have regular := reg F D S T B geo.1 sing two box ts sep (fun _ h ↦ h.2.2.1)
  have null := nil F D S T B geo.1 sing two box ts sep (fun _ h ↦ h.2.2.2)
  let Q := {p ∈ T | ¬regularAt F D S R p ∧ ¬nullAt F D S R p}
  have sub : Q ⊆ S := fun _ h ↦ ts h.1
  have full : thin D (finrank K D) S := fun _ _ ↦ ⟨D,le_rfl,fun _ _ h ↦ h⟩
  have num := countByImage (zero_lt_one.trans_le hr) le inside full le_rfl sub
    (fun x hx y hy ↦ sep x hx.1 y hy.1)
    ((classes D B (by omega) one).subset (Set.image_mono (sub.trans inside)))
  let W := {x | ∃ p ∈ Q, x ∈ group D S R p}

  have low : CardBound W (L*B^((10:ℝ)-2)) := by
    have point (p : Q) : CardBound (group D S R p.val) (d*B^(cost k)) := by
      have hs := sub p.property
      have cap := cut box hs hs.2.1 p.property.2.1
      rw [dim] at cap
      exact localCount F D S B R eff one hr box
        (shrink (le.trans (le_mul_of_one_le_left bp.le big))) some _ hs cap
        (sharpLowSection geo.1 (properD (dim.le.trans lk)) sing box hs p.property.2.1 p.property.2.2)
    apply (cardBound_of_set_cover num W (fun p : Q ↦ group D S R p.val)
      (by rintro x ⟨p,hp,hx⟩; exact ⟨⟨p,hp⟩,hx⟩) (by positivity) point).weaken
    rw [dim]
    have gain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left height hc.le) (by positivity : 0 ≤ B^(10-k)))
      (by positivity : 0 ≤ packConst K 10*(B/R)^k)
    exact (mul_le_mul_of_nonneg_right gain (by positivity)).trans (totalExponent hk lk one hc hd pc)
  have total := (outside.union ((out M (le_max_left ..)).union (out N (le_max_right ..)))).union
    (regular.union (null.union low))
  apply (total.subset ?_).weaken
  · norm_num only [Nat.cast_ofNat]
    rw [←mul_assoc,←add_mul,←add_mul,←add_mul,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  intro x hx
  by_cases ok : ∀ q ∈ E, eval x q ≠ 0
  case neg =>
    push Not at ok
    exact Or.inl (Or.inl ⟨hx,ok⟩)
  by_cases err : x ∈ trouble M ∪ trouble N
  · exact Or.inl (Or.inr err)
  rw [Set.mem_union,not_or] at err
  have xs : x ∈ S := ⟨hx,ok,err⟩
  obtain ⟨p,pt,mem⟩ : ∃ p ∈ T, x ∈ group D S R p := by
    by_cases xt : x ∈ T
    · exact ⟨x,xt,centreMem hr D xs⟩
    obtain ⟨p,pt,hit⟩ := cover x xs xt
    exact ⟨p,pt,xs,hit⟩
  by_cases good : regularAt F D S R p
  · exact Or.inr (Or.inl ⟨p,pt,good,mem⟩)
  by_cases dead : nullAt F D S R p
  · exact Or.inr (Or.inr (Or.inl ⟨p,pt,dead,mem⟩))
  exact Or.inr (Or.inr (Or.inr ⟨p,⟨pt,good,dead⟩,mem⟩))

end DimensionGrowth
