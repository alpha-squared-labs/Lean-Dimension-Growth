/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianAlignedSum
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianEndpoints
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! At zero binary displacement the nonopposite Hermitian fibre has a
single nonzero Hermitian direction. An extension-field scale and a
punctured residue-field ratio give the original trace. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def segreHermitianStationaryPoint (k : Type) [Field k] {E : Type} [Field E] [Algebra k E] [FiniteDimensional k E]
    (X : Vec E 2) (z : E × k) : k × k × Vec E 2 := ((1-z.2)/Algebra.norm k z.1,z.2/Algebra.norm k z.1,z.1 • X)

theorem segreHermitian_stationaryPresentation (deg : finrank k E=2) (W : Vec E 4) (z : k × k × Vec E 2)
    (hit : segreHermitianPairOpen 0 W z) : ∃ X : Vec E 2,X≠0 ∧ W=segreHermitianValue k X := by
  rcases z with ⟨b,r,x⟩
  obtain ⟨br,nx,_,eq⟩ := hit
  have nm := right_ne_zero_of_mul br
  obtain ⟨g,vg⟩ := FiniteField.norm_surjective k E (b+r)
  have ng : g≠0 := fun h ↦ nm (by simpa [h] using vg.symm)
  refine ⟨g • x,smul_ne_zero ng nx,?_⟩
  change algebraMap k E b • segreHermitianValue k x+algebraMap k E r • segreHermitianValue k (x+0)=W at eq
  rw [segreHermitianValue_scale deg,vg,map_add,add_smul];simpa only [add_zero] using eq.symm

theorem segreHermitian_stationaryFibre (deg : finrank k E=2) (X : Vec E 2) (nx : X≠0) :
    Set.BijOn (segreHermitianStationaryPoint k X) {z : E × k | z.1≠0 ∧ z.2≠0 ∧ z.2≠1}
      {v | segreHermitianPairOpen 0 (segreHermitianValue k X) v} := by
  have hx : segreHermitianValue k X≠0 := fun h ↦ nx ((hermitianValue_zero X).mp h)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,t⟩ ⟨nu,nt,t1⟩
    have N := (Algebra.norm_ne_zero_iff (R:=k)).mpr nu
    have sum : (1-t)/Algebra.norm k u+t/Algebra.norm k u=(Algebra.norm k u)⁻¹ := by field_simp;ring
    have npoint := smul_ne_zero nu nx
    refine ⟨mul_ne_zero (mul_ne_zero (div_ne_zero (sub_ne_zero.mpr t1.symm) N) (div_ne_zero nt N)) (sum.trans_ne (inv_ne_zero N)),npoint,?_,?_⟩
    · change u • X + 0 ≠ 0
      simpa only [add_zero] using npoint
    · change algebraMap k E ((1-t)/Algebra.norm k u) • segreHermitianValue k (u • X)+algebraMap k E (t/Algebra.norm k u) •
        segreHermitianValue k (u • X+0)=_
      rw [add_zero,←add_smul,←map_add,sum,segreHermitianValue_scale deg,smul_smul,←map_mul,inv_mul_cancel₀ N,map_one,one_smul]
  · rintro ⟨u,t⟩ hu ⟨v,s⟩ _ eq
    have point : u • X=v • X := congrArg (fun v : k × k × Vec E 2 ↦ v.2.2) eq
    obtain rfl := smul_left_injective E nx point
    have ratio : t/Algebra.norm k u=s/Algebra.norm k u := congrArg (fun v : k × k × Vec E 2 ↦ v.2.1) eq
    exact Prod.ext rfl ((div_left_inj₀ ((Algebra.norm_ne_zero_iff (R:=k)).mpr hu.1)).mp ratio)
  · rintro ⟨b,r,x⟩ ⟨br,non,_,eq⟩
    let m := b+r
    let ι := algebraMap k E
    have nm : m≠0 := right_ne_zero_of_mul br
    change ι b • segreHermitianValue k x+ι r • segreHermitianValue k (x+0)=_ at eq
    rw [add_zero,←add_smul,←map_add] at eq
    have point (i j : Fin 2) : x i*((ι m) • (hermitianConj k E ∘ x)) j=X i*(hermitianConj k E ∘ X) j := by
      have coord := congrFun eq (rulingEntry false i j)
      change ι m*segreRulingTensor false x (hermitianConj k E ∘ x) _=segreRulingTensor false X (hermitianConj k E ∘ X) _ at coord
      rw [rulingEntry_value,rulingEntry_value] at coord
      change _*(ι m*_)=_;linear_combination coord
    have nc : hermitianConj k E ∘ X≠0 := fun zero ↦ nx (funext fun i ↦ (map_eq_zero _).mp (congrFun zero i))
    obtain ⟨u,nu,xu,_⟩ := tensorFactors nx nc point
    have N := (Algebra.norm_ne_zero_iff (R:=k)).mpr nu
    have mN : m*Algebra.norm k u=1 := by
      apply ι.injective
      apply smul_left_injective E hx
      change ι (m * Algebra.norm k u) • segreHermitianValue k X = ι 1 • segreHermitianValue k X
      rw [show ι 1=1 from ι.map_one,one_smul,map_mul,←smul_smul,←segreHermitianValue_scale deg,←xu]
      exact eq
    let t := r*Algebra.norm k u
    have nt : t≠0 := mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul br)) N
    have bN : 1-t=b*Algebra.norm k u := by change 1-r*_=b*_;dsimp only [m] at mN;linear_combination -mN
    have one : t≠1 := fun h ↦ mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul br)) N
      (bN.symm.trans (by rw [h,sub_self]))
    exact ⟨(u,t),⟨nu,nt,one⟩,Prod.ext ((div_eq_iff N).mpr bN) (Prod.ext (mul_div_cancel_right₀ _ N) xu.symm)⟩

private theorem hermitianStationaryBound (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) (L : Dual k E) (D : k)
    (active : L≠0 ∨ D≠0) :
    ‖∑ z : E × k, if z.1≠0 ∧ z.2≠0 ∧ z.2≠1 then ψ (L z.1+D*z.2) else 0‖≤3*(residueSize k)^2 := by
  let q := residueSize k
  let f (z : E × k) := ψ (L z.1+D*z.2)
  let h (z : E × k) := if z.1≠0 ∧ z.2≠0 ∧ z.2≠1 then f z else 0
  have zero : (∑ z : E × k,f z)=0 := by
    simp only [f,Fintype.sum_prod_type,AddChar.map_add_eq_mul,←Finset.mul_sum,←Finset.sum_mul,sum_char_mul ψ nt,sum_char_linear ψ nt]
    rcases active with r|r <;> simp [r]
  have cost (u : E) (t : k) : ‖h (u,t)-f (u,t)‖≤(if u=0 then 1 else 0)+(if t=0 then 1 else 0)+(if t=1 then 1 else 0) := by
    by_cases nu : u=0 <;> by_cases z : t=0 <;> by_cases one : t=1 <;> simp_all [h,f,AddChar.norm_apply]
  change ‖∑ z,h z‖≤_
  rw [show (∑ z,h z)=∑ z,(h z-f z) from by rw [Finset.sum_sub_distrib,zero,sub_zero],Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : E,∑ t : k,((if u=0 then (1:ℝ) else 0)+(if t=0 then 1 else 0)+(if t=1 then 1 else 0)) := (norm_sum_le ..).trans
      (Finset.sum_le_sum fun u _ ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun t _ ↦ cost u t))
    _ = q+2*q^2 := by simp [Finset.sum_add_distrib,Module.card_eq_pow_finrank (K:=k) (V:=E),deg,q,residueSize];ring
    _ ≤ _ := by have oq : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos;nlinarith [mul_nonneg (sub_nonneg.mpr oq) (zero_le_one.trans oq)]

theorem segreHermitian_stationaryTrace (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) (X : Vec E 2)
    (nx : X≠0) (d : Dual k (Vec E 4)) (w : Dual k (Vec E 2)) :
    let S := segreHermitianPairSum ψ 0 (segreHermitianValue k X) d w
    ‖S‖≤(residueSize k)^3 ∧ (w.comp (segreHermitianPointLine k X)≠0 ∨ d (segreHermitianValue k X)≠0 → ‖S‖≤3*(residueSize k)^2) := by
  let L := w.comp (segreHermitianPointLine k X)
  let D := d (segreHermitianValue k X)
  let T := ∑ z : E × k,if z.1≠0 ∧ z.2≠0 ∧ z.2≠1 then ψ (L z.1+D*z.2) else 0
  have eq : T=segreHermitianPairSum ψ 0 (segreHermitianValue k X) d w := by
    unfold T segreHermitianPairSum
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have bij := segreHermitian_stationaryFibre deg X nx
    apply Finset.sum_bij (fun z _ ↦ segreHermitianStationaryPoint k X z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,bij.1 (Finset.mem_filter.mp hz).2⟩)
      (fun _ h _ j e ↦ bij.2.1 (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp j).2 e)
    · intro y hy
      obtain ⟨z,on,value⟩ := bij.2.2 (Finset.mem_filter.mp hy).2
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,value⟩
    · rintro ⟨u,t⟩ hz
      have nu := (Finset.mem_filter.mp hz).2.1
      have nn := (Algebra.norm_ne_zero_iff (R:=k)).mpr nu
      apply congrArg ψ
      change w (u • X)+d (segreHermitianValue k X)*t=t/Algebra.norm k u*d (segreHermitianValue k (u • X+0))+w (u • X)
      rw [add_zero,segreHermitianValue_scale deg,IsScalarTower.algebraMap_smul E,d.map_smul,smul_eq_mul]
      field_simp;ring
  dsimp only
  rw [←eq]
  refine ⟨(norm_sum_le ..).trans ?_,fun active ↦ hermitianStationaryBound deg ψ nt L D active⟩
  calc
    _ ≤ ∑ _ : E × k,(1:ℝ) := Finset.sum_le_sum fun z _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [residueSize,Module.card_eq_pow_finrank (K:=k) (V:=E),deg];ring

end DimensionGrowth
