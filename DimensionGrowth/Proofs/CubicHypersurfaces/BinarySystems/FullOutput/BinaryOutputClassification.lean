/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputRanks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultant

/-! The two binary outputs of a rank-two image either have nonzero
resultant or have a common projective zero over the field of the flag.
Together with the other three possible ranks this exhausts every flag. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
theorem binaryPencilResultant_commonZero_of_odd [NeZero (2:k)] (Q : Matrix (Fin 3) (Fin 2) k)
    (inj : Function.Injective Q.mulVec) (res : binaryPencilResultant Q=0) :
    ∃ v : Vec k 2, v≠0 ∧ ∀ a : Vec k 2, quad (binarySymmetricEntries (Q *ᵥ a)) v=0 := by
  let c := binaryOutputPairMinor Q
  have disc : (c 0 2)^2=4*c 0 1*c 1 2 := sub_eq_zero.mp res
  have relation (a : Vec k 2) :
      c 1 2*(Q *ᵥ a) 0-c 0 2*(Q *ᵥ a) 1+c 0 1*(Q *ᵥ a) 2=0 := by
    simp only [c,binaryOutputPairMinor_formula,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  have evalPair (b : Vec k 3) (x y : k) :
      quad (binarySymmetricEntries b) ![x,y]=b 0*x^2+2*b 1*x*y+b 2*y^2 := by
    simp [quad,dot,binarySymmetricEntries,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  by_cases first : c 1 2≠0
  · refine ⟨![2*c 1 2,-c 0 2],fun z ↦ (mul_ne_zero (NeZero.ne (2:k)) first) (congrFun z 0),fun a ↦ ?_⟩
    rw [evalPair]
    linear_combination 4*c 1 2*relation a + (Q *ᵥ a) 2*disc
  have cz : c 1 2=0 := not_ne_iff.mp first
  have middle : c 0 2=0 := pow_eq_zero_iff (by decide : 2≠0) |>.mp (by simpa only [cz,mul_zero] using disc)
  have last : c 0 1≠0 := by
    intro iz
    have vanish (i j : Fin 3) : binaryOutputPairMinor Q i j=0 := by
      have h₀ := iz; have h₁ := middle; have h₂ := cz
      change binaryOutputPairMinor Q 0 1=0 at h₀
      change binaryOutputPairMinor Q 0 2=0 at h₁
      change binaryOutputPairMinor Q 1 2=0 at h₂
      simp only [binaryOutputPairMinor_formula] at h₀ h₁ h₂ ⊢
      fin_cases i <;> fin_cases j <;> simp only [sub_eq_zero] at h₀ h₁ h₂ ⊢ <;> grind [mul_comm]
    have someEntry : ∃ i, Q i 0≠0 := by
      by_contra! all
      have ker : Q *ᵥ (Pi.single 0 1 : Vec k 2)=0 := by ext i; simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,all]
      have impossible := congrFun (inj (ker.trans Q.mulVec_zero.symm)) 0
      simp at impossible
    obtain ⟨i,nonzero⟩ := someEntry
    let v : Vec k 2 := ![Q i 1,-Q i 0]
    have ker : Q *ᵥ v=0 := by
      ext j
      simpa [v,mulVec,dotProduct,binaryOutputPairMinor_formula,Fin.sum_univ_two,sub_eq_add_neg] using vanish j i
    exact (neg_ne_zero.mpr nonzero) (congrFun (inj (ker.trans Q.mulVec_zero.symm)) 1)
  refine ⟨![0,1],fun z ↦ one_ne_zero (congrFun z 1),fun a ↦ ?_⟩
  have h := relation a
  rw [cz,middle,zero_mul,zero_mul,sub_zero,zero_add] at h
  simpa only [evalPair,zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,zero_add,one_pow,mul_one]
    using (mul_eq_zero.mp h).resolve_left last

theorem binaryPencilResultant_commonZero (Q : Matrix (Fin 3) (Fin 2) k)
    (inj : Function.Injective Q.mulVec) (res : binaryPencilResultant Q=0) :
    ∃ v : Vec k 2, v≠0 ∧ ∀ a : Vec k 2, quad (binarySymmetricEntries (Q *ᵥ a)) v=0 :=
  binaryPencilResultant_commonZero_of_odd Q inj res

def sharedRootBinaryOutput (F : Poly k n) (S H : Submodule k (Vec k n)) : Prop :=
  ∃ P : BinaryOutputCoordinates F S H, finrank k P.output.range=2 ∧
    ∃ t : Vec k 2, t≠0 ∧ ∀ s : S, quad (binarySymmetricEntries (P.output s)) t=0

omit [CharZero k] in
theorem normalFlag_binaryOutputClassification_of_odd [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) :
    S ≤ sectionVertexSpace F H ∨
    oneBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ nonzeroSquareOutput F S H ∨
    fullBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨
    coprimeBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ sharedRootBinaryOutput F S H := by
  obtain ⟨P⟩ := normalFlag_binaryOutputCoordinates_of_odd hom flag width
  have bound := P.output.range.finrank_le.trans_eq (finrank_fin_fun k)
  by_cases zero : finrank k P.output.range=0
  · exact Or.inl (P.zero_iff.mp zero)
  right
  by_cases one : finrank k P.output.range=1
  · rcases P.rankOne_of_odd hom flag width one with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  right; right
  by_cases three : finrank k P.output.range=3
  · exact Or.inl (P.full_of_rank_three flag three)
  right
  have two : finrank k P.output.range=2 := by omega
  obtain ⟨u,Q,onto,inj,eq⟩ := P.imageBasis two
  by_cases res : binaryPencilResultant Q=0
  · obtain ⟨t,nt,root⟩ := binaryPencilResultant_commonZero_of_odd Q inj res
    exact Or.inr ⟨P,two,t,nt,fun s ↦ eq s ▸ root (u s)⟩
  refine Or.inl ⟨inf_le_left,flag.2.1,flag.2.2.1,P.normal,u,Q,P.normal_surjective,onto,res,
    P.normal_kernel,?_,fun s w v ↦ by rw [eq]; exact P.tensor s w v⟩
  intro s
  have kernel : u s=0 ↔ P.output s=0 := by rw [← eq s,← Q.mulVec_zero,inj.eq_iff]
  exact kernel.trans ((P.output_kernel s).trans (and_iff_right s.property).symm)

theorem normalFlag_binaryOutputClassification {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) :
    S ≤ sectionVertexSpace F H ∨
    oneBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ nonzeroSquareOutput F S H ∨
    fullBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨
    coprimeBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ sharedRootBinaryOutput F S H :=
  normalFlag_binaryOutputClassification_of_odd hom flag width

end DimensionGrowth
