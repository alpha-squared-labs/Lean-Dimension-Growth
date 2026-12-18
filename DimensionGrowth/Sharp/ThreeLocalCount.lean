/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyCount
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilCount
public import DimensionGrowth.Sharp.LocalDisplacements
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ThreeHeavyPencilCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

def slopeBound {K : Type} [Field K] [NumberField K]
    (Z : Vec K 9 →ₗ[K] Vec K 4) (X : Set (Vec K 9)) (R C : ℝ) (e : K) : Prop :=
  let U := integralBoxSpan (LinearMap.ker Z) (2^finrank ℚ K*R^(99/100:ℝ))
  ∀ t : K, t ≠ e → CardBound {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 = t}
    (C*R^(174/25-99/100*(finrank K U:ℝ))*planeHeight U)

theorem threeLayerCount (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] :
    ∃ c > (0:ℝ), ∀ (G : Poly K 7) (L : Vec K 9 →ₗ[K] Vec K 7) (σ : Equiv.Perm (Fin 7)) (X S : Set (Vec K 9))
      (R C : ℝ) (e : K), effective G = 7 → threeHeavyBinarySystem G σ → 1 ≤ R → 0 < C →
      narrow (threeHeavyBaseMap L σ) X (R^(99/100:ℝ)) → S ⊆ X → slopeBound (threeHeavyBaseMap L σ) X R C e →
      (∀ p ∈ S, (L p) (σ 1) ≠ 0 ∧ (L p) (σ 0)/(L p) (σ 1) ≠ e ∧
        1 ≤ finrank K (fibreDifferenceSpan (L '' X) (L p) (fun i : Fin 4 ↦ σ (i.castAdd 3))
          (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))) ∧ sortedFibreIsKernel (m := 4) (h := 3) G (L '' X) (L p) σ) →
      CardBound S ((c*C)*R^(174/25:ℝ)) := by
  classical
  obtain ⟨D,hD,displacements⟩ := shortSubspaceBox_count lattice K 9
  let m := (2:ℝ)^finrank ℚ K
  have mu : 1 ≤ m := one_le_pow₀ (by norm_num)
  have mp := zero_lt_one.trans_le mu
  have dp := zero_lt_one.trans_le hD
  refine ⟨4*D*m^9,by positivity,?_⟩
  intro G L σ X S R C e rank binary hR hC box sub planes points
  let r := R^(99/100:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hR (by norm_num)
  let Z := threeHeavyBaseMap L σ
  let T := threeHeavyTopMap L σ
  let U := integralBoxSpan (LinearMap.ker Z) (m*r)
  let a := finrank K U
  let J := planeHeight U
  let H := {h ∈ ((LinearMap.ker Z : Submodule K _) : Set _) ∩ integralBox K 9 (m*r) | T h ≠ 0}
  let V := C*R^(174/25-99/100*(a:ℝ))*J
  have rp := zero_lt_one.trans_le hR
  have pr := zero_lt_one.trans_le hr
  have jp : 0 < J := Height.mulHeight_pos _
  have vp : 0 < V := by dsimp only [V]; positivity
  have num := (displacements (LinearMap.ker Z) (m*r) (one_le_mul_of_one_le_of_one_le mu hr)).subset
    (S := H) (fun _ h ↦ h.1)
  let directions (h : Vec K 9) : Finset K := if ok : T h ≠ 0 then
    (threeHeavy_displacementDirections rank σ binary (T h) ok).choose else ∅
  have two {h} (hh : h ∈ H) : (directions h).card ≤ 2 ∧ ∀ p : Vec K 9, Z p 1 ≠ 0 →
      eval (L p) (fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) (T h)) = 0 →
      Z p 0/Z p 1 ∈ directions h := by
    obtain ⟨bound,hit⟩ := (threeHeavy_displacementDirections rank σ binary (T h) hh.2).choose_spec
    simp only [directions,dite_eq_left hh.2]
    exact ⟨bound,fun p ↦ hit (L p)⟩
  let Y (h : Vec K 9) := {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 ≠ e ∧ y 0/y 1 ∈ directions h}
  have bw (h) (hh : h ∈ H) : CardBound (Y h) (2*V) := by
    let indices := (directions h).erase e
    have size : CardBound (indices : Set K) 2 := ⟨indices.finite_toSet,by
      rw [Set.ncard_coe_finset]
      exact_mod_cast ((directions h).card_erase_le.trans (two hh).1)⟩
    refine cardBound_of_set_cover size (Y h) (fun t ↦ {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 = t.val}) ?_ vp.le ?_
    · rintro y ⟨inX,nonzero,away,hit⟩
      exact ⟨⟨_,Finset.mem_erase.mpr ⟨away,hit⟩⟩,inX,nonzero,rfl⟩
    · intro t
      exact planes t.val (Finset.mem_erase.mp t.property).1
  have total := countTaggedFibres (m := 2) (S := S) Z Y num (by positivity : 0 ≤ 2*V) bw (by
    rintro ⟨_,p,hp,rfl⟩
    obtain ⟨nonzero,away,big,full⟩ := points p hp
    obtain ⟨tag,f,inj,fit⟩ := threeLocal G L σ X p r box (sub hp) big full
    refine ⟨tag,f,inj,?_⟩
    intro x hx same
    obtain ⟨ker,short,nh,on⟩ := fit x (sub hx) same
    have fh : f x ∈ H := ⟨⟨ker,short⟩,nh⟩
    exact ⟨fh,⟨p,sub hp,rfl⟩,nonzero,away,(two fh).2 p nonzero on⟩)
  have dim : a ≤ 9 := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
  have exponent : r^a*R^(174/25-99/100*(a:ℝ)) = R^(174/25:ℝ) := by
    rw [show r = _ from rfl,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp]; ring_nf
  apply total.weaken
  change 2*(D*(m*r)^a/J*(2*V)) ≤ ((4*D*m^9)*C)*R^(174/25:ℝ)
  calc
    _ = ((4*D*m^a)*C)*(r^a*R^(174/25-99/100*(a:ℝ))) := by dsimp only [V]; rw [mul_pow]; field_simp; ring
    _ ≤ _ := by rw [exponent]; gcongr

end DimensionGrowth.SharpHeavy
