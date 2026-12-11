/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricExceptionalRadicalOutputs
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionVertexResidue

/-! A single nonsingular binary output cannot support the square of
a hyperplane equation whose restriction to the section is nonzero. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {K : Type} [Field K] [Infinite K] [NeZero (2:K)] {n R : ℕ}

private theorem oneBinary_commonFactor_eq (F : Poly K n) (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A E S H : Submodule K (Vec K n)} (flag : normalFlag F A S H R) (width : finrank K S+3=n)
    (one : oneBinaryOutput F E S H) (rad : finrank K A=3) (J : Submodule K (Vec K n))
    (jd : finrank K J+1=n) (van : ∀ a∈A,∀ x∈J,eval x (polar F a)=0) : J=H := by
  by_contra diff
  obtain ⟨_,_,hd,L,φ,Q,sur,_,sym,nd,kerL,_,value⟩ := one
  have proper : J≠⊤ := by rintro rfl;rw [finrank_top,finrank_fin_fun] at jd;omega
  obtain ⟨l,nl,le⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [finrank_fin_fun] at dk
  have eq : J=l.ker := Submodule.eq_of_le_of_finrank_eq le (by omega)
  obtain ⟨w,hw⟩ := (dotProductEquiv K (Fin n)).surjective l
  have evalW (x) : w ⬝ᵥ x=l x := DFunLike.congr_fun hw x
  have fullOutputs := quadricRadical_commonFactor_fullOutputs hom full flag width rad w
    (fun h ↦ nl (hw.symm.trans (h ▸ map_zero _))) (fun a ha x hz ↦ van a ha x (eq ▸ (show x∈l.ker from (evalW x).symm.trans hz)))
  dsimp only at fullOutputs
  rw [hw] at fullOutputs
  obtain ⟨a,ha,square⟩ := fullOutputs.2 l fullOutputs.1
  let s : S := ⟨a,flag.1 ha⟩
  have diag (x : H) : φ s*quad Q (L x)=l x.val*l x.val := (value s x).symm.trans (square x.val)
  have off : ¬H≤J := fun h ↦ diff (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
  obtain ⟨t,th,tj⟩ := Set.not_subset.mp off
  have scalar : φ s≠0 := by
    have nz : l t≠0 := fun zero ↦ tj (eq ▸ (show t∈l.ker from zero))
    intro zero
    have z := diag ⟨t,th⟩
    rw [zero,zero_mul] at z
    exact mul_ne_zero nz nz z.symm
  have dim := H.finrank_sup_add_finrank_inf_eq J
  have upper : finrank K (H ⊔ J : Submodule K (Vec K n))≤n := (Submodule.finrank_le _).trans_eq (finrank_fin_fun K)
  obtain ⟨t,tmem,out⟩ := Set.not_subset.mp (show ¬H ⊓ J≤S from fun h ↦ by have := Submodule.finrank_mono h;omega)
  let x : H := ⟨t,tmem.1⟩
  have lx : l x.val=0 := le tmem.2
  have nx : L x≠0 := fun z ↦ out ((kerL x).mp z)
  have rated : Q*ᵥ L x≠0 := fun z ↦ nx ((Matrix.mulVec_injective_of_det_ne_zero nd) (z.trans Q.mulVec_zero.symm))
  obtain ⟨i,ni⟩ : ∃ i,(Q*ᵥ L x) i≠0 := by contrapose! rated;exact funext rated
  obtain ⟨y,ey⟩ := sur (Pi.single i 1)
  have cross : L y ⬝ᵥ Q*ᵥ L x≠0 := by simpa only [ey,single_dotProduct,one_mul] using ni
  have sum := diag (x+y)
  rw [map_add,show (x+y).val=x.val+y.val from rfl,map_add,lx,zero_add] at sum
  have diffQ : quad Q (L x+L y)=quad Q (L x)+quad Q (L y)+2*(L y ⬝ᵥ Q*ᵥ L x) := by
    change (_+_) ⬝ᵥ Q *ᵥ (_+_)=_ ⬝ᵥ _ + _ ⬝ᵥ _ + _
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=L x) (y:=L y)]
    ring
  have dx := diag x
  rw [lx,mul_zero] at dx
  rw [diffQ] at sum
  exact (mul_ne_zero (mul_ne_zero (NeZero.ne (2:K)) scalar) cross) (by linear_combination sum-dx-diag y)

theorem quadricOneBinary_endpointOpen {k : Type} [Field k] [NeZero (2:Alg k)] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F=n) {A E S : Submodule (Alg k) (Vec (Alg k) n)}
    {H : Submodule k (Vec k n)} (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (width : finrank (Alg k) S+3=n) (one : oneBinaryOutput (geometric F) E S (baseSpace H)) :
    quadricEndpointOpen (geometric F) A (baseSpace H) R = {x | x∉baseSpace H} := by
  ext x
  exact ⟨And.left,fun hx ↦ ⟨hx,fun J _ rad dim ne van ↦ (ne (oneBinary_commonFactor_eq _ (hom.map _)
    ((effective_baseChange (E:=Alg k) F).trans full) flag width one rad J dim van)).elim⟩⟩

end DimensionGrowth
