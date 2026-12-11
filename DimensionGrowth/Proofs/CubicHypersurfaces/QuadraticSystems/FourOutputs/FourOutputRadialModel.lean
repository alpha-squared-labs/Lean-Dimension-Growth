/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointRadialCubicSums

/-! The ground-field four-output model with three rational free
directions, a ternary cubic and a binary quadratic Veronese map. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

def endpointBinaryScalarFibre (Q : Vec k 2 → Vec k 3) (v : Vec k 3) :
    Finset (k × Vec k 2) :=
  Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧ p.1 • Q p.2 + v = 0

/-- The entire nonzero-output scalar fibre is a single dilation
orbit with its original scalar b=b₀/r². -/
theorem endpointBinaryScalarFibre_sum (Q : Vec k 2 → Vec k 3) (v : Vec k 3) (nv : v ≠ 0)
    (scale : ∀ (a : k) z, Q (a • z) = a^2 • Q z) (nozero : ∀ z, Q z = 0 ↔ z = 0)
    (projective : ∀ z u, Q z ∈ k ∙ Q u → z ∈ k ∙ u)
    (b₀ : k) (z₀ : Vec k 2) (chosen : (b₀,z₀) ∈ endpointBinaryScalarFibre Q v)
    (g : k × Vec k 2 → ℂ) :
    ∑ p ∈ endpointBinaryScalarFibre Q v, g p =
      ∑ r ∈ (Finset.univ : Finset k).erase 0, g (b₀/r^2,r • z₀) := by
  obtain ⟨bne,eq⟩ := (Finset.mem_filter.mp chosen).2
  have nz : Q z₀ ≠ 0 := fun h ↦ nv (by simpa only [h,smul_zero,zero_add] using eq)
  have nz₀ : z₀ ≠ 0 := fun h ↦ nz ((nozero z₀).mpr h)
  symm
  refine Finset.sum_bij (fun r _ ↦ (b₀/r^2,r • z₀)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr
    have rn := (Finset.mem_erase.mp hr).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero bne (pow_ne_zero _ rn),?_⟩
    change (b₀/r^2) • Q (r • z₀) + v = 0
    rwa [scale,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ rn)]
  · intro r hr s hs h
    exact smul_left_injective k nz₀ (congrArg Prod.snd h)
  · rintro ⟨b,z⟩ h
    obtain ⟨bn,hb⟩ := (Finset.mem_filter.mp h).2
    have equal : b • Q z = b₀ • Q z₀ := add_right_cancel (hb.trans eq.symm)
    have line : Q z ∈ k ∙ Q z₀ := Submodule.mem_span_singleton.mpr ⟨b⁻¹*b₀,by
      rw [←smul_smul,←equal,inv_smul_smul₀ bn]⟩
    obtain ⟨r,rz⟩ := Submodule.mem_span_singleton.mp (projective z z₀ line)
    have rn : r ≠ 0 := by
      intro h
      have zz : z = 0 := by rw [←rz,h,zero_smul]
      exact nv (by simpa only [(nozero z).mpr zz,smul_zero,zero_add] using hb)
    have c : b*r^2 = b₀ := smul_left_injective k nz (by rwa [←rz,scale,smul_smul] at equal)
    exact ⟨r,Finset.mem_erase.mpr ⟨rn,Finset.mem_univ _⟩,Prod.ext ((div_eq_iff (pow_ne_zero _ rn)).mpr c.symm) rz⟩

def endpointFourOutputBlockSum (ψ : AddChar k ℂ) (Q : Vec k 2 → Vec k 3) (G : Poly k (3+2))
    (v l : Vec k 3) (d : Vec k 2) : ℂ :=
  ∑ p ∈ endpointBinaryScalarFibre Q v, ∑ y : Vec k 3, ψ (p.1*eval (Fin.append y p.2) G + dot l y + dot d p.2)

/-- Full scalar summation on the rational Veronese model costs at most
4q³ before the multiplier q³/q from the three free coordinates. -/
theorem endpointFourOutputBlock_bound (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (Q : Vec k 2 → Vec k 3)
    (scale : ∀ (a : k) z, Q (a • z) = a^2 • Q z) (nozero : ∀ z, Q z = 0 ↔ z = 0)
    (projective : ∀ z u, Q z ∈ k ∙ Q u → z ∈ k ∙ u) (G : Poly k (3+2)) (hom : G.IsHomogeneous 3)
    (top : freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0) (v l : Vec k 3) (d : Vec k 2) :
    ‖endpointFourOutputBlockSum ψ Q G v l d‖ ≤ 4*(Fintype.card k:ℝ)^3 := by
  classical
  let A := (Finset.univ : Finset k).erase 0
  let term (b : k) (z : Vec k 2) := ∑ y : Vec k 3, ψ (b*eval (Fin.append y z) G+dot l y+dot d z)
  change ‖∑ p ∈ endpointBinaryScalarFibre Q v, term p.1 p.2‖ ≤ _
  by_cases zero : v = 0
  · subst v
    have sums : (∑ p ∈ endpointBinaryScalarFibre Q 0, term p.1 p.2) = ∑ b ∈ A, term b 0 := by
      symm
      refine Finset.sum_bij (fun b _ ↦ (b,0)) ?_ (fun _ _ _ _ eq ↦ congrArg Prod.fst eq) ?_ (fun _ _ ↦ rfl)
      · intro b hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp hb).1,?_⟩
        simp [(nozero 0).mpr rfl]
      · rintro ⟨b,z⟩ h
        obtain ⟨bn,eq⟩ := (Finset.mem_filter.mp h).2
        have bz : b • Q z = 0 := by simpa using eq
        have zz := (nozero z).mp ((smul_eq_zero.mp bz).resolve_left bn)
        exact ⟨b,Finset.mem_erase.mpr ⟨bn,Finset.mem_univ _⟩,Prod.ext rfl zz.symm⟩
    let P := freezeTrailing (m := 3) (0:Vec k 2) G
    have identical : (∑ b ∈ A, term b 0) = ∑ y : Vec k 3, ψ (dot l y)*(∑ b ∈ A, ψ (b*eval y P)) := by
      simp only [term,show dot d (0:Vec k 2) = 0 from dotProduct_zero _,AddChar.map_add_eq_mul,
        AddChar.map_zero_eq_one,mul_one]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum,show eval y P = eval (Fin.append y (0:Vec k 2)) G from eval_freezeTrailing ..]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)
    rw [sums,identical]
    exact endpointRadialCubic_sum P top (cubicSlice_leading G hom 0).1 ψ nontriv _ (fun y ↦ (AddChar.norm_apply ..).le)
  · rcases (endpointBinaryScalarFibre Q v).eq_empty_or_nonempty with empty | ⟨⟨b,z⟩,on⟩
    · rw [empty,Finset.sum_empty,norm_zero]; positivity
    obtain ⟨bn,_⟩ := (Finset.mem_filter.mp on).2
    obtain ⟨P,ne,degree,values⟩ := endpointTernarySlice_polynomial G hom top b bn z l (dot d z)
    rw [endpointBinaryScalarFibre_sum Q v zero scale nozero projective b z on (fun p ↦ term p.1 p.2)]
    have dilate (r : k) (hr : r ∈ A) : term (b/r^2) (r • z) = ∑ y : Vec k 3, ψ (r*eval y P) := by
      have rn := (Finset.mem_erase.mp hr).1
      let e : Vec k 3 ≃ Vec k 3 := {
        toFun := (r • ·)
        invFun := (r⁻¹ • ·)
        left_inv := fun y ↦ inv_smul_smul₀ rn y
        right_inv := fun y ↦ smul_inv_smul₀ rn y }
      unfold term
      rw [←e.sum_comp]
      apply Finset.sum_congr rfl
      intro y _
      have h : Fin.append (r • y) (r • z) = r • (Fin.append y z) := by
        funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
      change ψ (b/r^2*eval (Fin.append (r • y) (r • z)) G+dot l (r • y)+dot d (r • z)) = _
      rw [h,hom.eval_smul,values]
      change ψ (b/r^2*(r^3*_)+l ⬝ᵥ (r • y)+d ⬝ᵥ (r • z)) = ψ (r*(b*_+l ⬝ᵥ y+d ⬝ᵥ z))
      rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl dilate,Finset.sum_comm]
    simpa only [one_mul] using endpointRadialCubic_sum P ne degree ψ nontriv (fun _ ↦ 1) (by simp)

omit [DecidableEq k] in
/-- The estimate on the original residue-field transform, in a
rational 3+3+2 frame. The cubic on the middle three variables is
arbitrary apart from having nonzero restriction at the origin of the
binary variables. -/
theorem fourNormalSingle_fourOutputRadial (E : Endpoint k 8 4 4)
    (e : Vec k 8 ≃ₗ[k] (Vec k 3 × Vec k (3+2))) (entire : ∀ z : Vec k 8, geomGrid E.openSet z)
    (Q : Vec k 2 → Vec k 3) (scale : ∀ (a : k) z, Q (a • z) = a^2 • Q z) (nozero : ∀ z, Q z = 0 ↔ z = 0)
    (projective : ∀ z u, Q z ∈ k ∙ Q u → z ∈ k ∙ u)
    (G : Poly k (3+2)) (hom : G.IsHomogeneous 3) (top : freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0)
    (form : ∀ a x, eval (e.symm (a,x)) E.F = dot a (Q (back x))+eval x G)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (freq : Vec k 8) :
    ‖E.original ψ 0 freq false‖ ≤ 4*residueSize k^5 := by
  classical
  let v := normalCovector e freq
  let w := tangentCovector e freq
  let l := (front w : Vec k 3)
  let d := (back w : Vec k 2)
  let q := Fintype.card k
  let H (x : Vec k (3+2)) := Q (back x)
  let g (x : Vec k (3+2)) := eval x G
  have formula := rationalDirections_originalFormula E e Set.univ H g
    (fun a x ↦ iff_of_true (entire _) (Set.mem_univ _)) form ψ nontriv freq
  have dual (y : Vec k 3) (z : Vec k 2) : dot w (Fin.append y z) = dot l y + dot d z := by
    change (∑ i : Fin (3+2), w i*Fin.append y z i) = _
    rw [Fin.sum_univ_add (fun i : Fin (3+2) ↦ w i*Fin.append y z i)]
    simp only [Fin.append_left,Fin.append_right]
    rfl
  have reduced : (∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ Set.univ H g v w b else 0) =
      endpointFourOutputBlockSum ψ Q G v l d := by
    unfold endpointFourOutputBlockSum endpointBinaryScalarFibre
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    by_cases bn : b = 0
    · simp [bn]
    rw [ite_eq_left bn,endpointScalarNormalSlice,←(Fin.appendEquiv (α := k) 3 2).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have append (y : Vec k 3) : (Fin.appendEquiv (α := k) 3 2) (y,z) = Fin.append y z := rfl
    have tail (y : Vec k 3) : (back (Fin.append y z) : Vec k 2) = z := funext (Fin.append_right y z)
    simp only [Set.mem_univ,true_and,append,H,tail,dual,bn,ne_eq,not_false_eq_true,g]
    by_cases on : b • Q z+v = 0 <;> simp [on,add_assoc]
  change E.original ψ 0 freq false = (q:ℂ)^3/q * _ at formula
  rw [formula,show (∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ Set.univ H g v w b else 0) = _ from reduced,
    norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have bound := endpointFourOutputBlock_bound ψ nontriv Q scale nozero projective G hom top v l d
  have pos : (0:ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ((q:ℝ)^3/q)*(4*(q:ℝ)^3) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by change _ = 4*(q:ℝ)^5; field_simp

end DimensionGrowth
