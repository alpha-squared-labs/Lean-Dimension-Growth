/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! For zero output the tangential frequency is on the displacement
line. A second compatible scalar forces the frequency to be zero. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

/-- A single scalar parametrizes the frequency over the entire
displacement space, giving codimension N-1 over the geometric field. -/
theorem quadricZeroOutput_jointSupport (N : ℕ) (pos : 1 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] (M : Mat k N) (B : Fin N → Poly k 3),
      (∀ i, (B i).IsHomogeneous 2) → ∃ S : Set (Vec (Alg k) ((N+3)+N)),
        complexity S b ∧ codimAtLeast S (N-1) ∧
        ∀ (d v : Vec k N) (p : Vec k 3) (U : k), v+U • quadricZeroCentreShift M B d p=0 →
          geomGrid S (Fin.append (Fin.append d p) v) := by
  let m := N+3
  obtain ⟨b,images⟩ := parametrizedImage_complexity m 1 (m+N) (m+1) 3
  refine ⟨b,?_⟩
  intro k _ M B hom
  let L := Alg k
  let ι := algebraMap k L
  let D := quadricZeroCentreShiftPolynomials M B
  let h (i : Fin m) : Poly L (m+1) := X (i.castAdd 1)
  let v (i : Fin N) : Poly L (m+1) := -(X ((0:Fin 1).natAdd m)*rename (Fin.castAdd 1) (geometric (D i)))
  let F := Fin.append h v
  let S := parametrizedImage (Set.univ : Set (Vec L m)) F
  have cAll : complexity (Set.univ : Set (Vec L m)) (m+1) := by
    let H : Chart L m := ⟨[],[]⟩
    exact ⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩
  have deg (i : Fin (m+N)) : (F i).totalDegree ≤ 3 := by
    cases i using Fin.addCases with
    | left j => simp [F,h]
    | right j =>
      rw [show F (j.natAdd m)=v j from Fin.append_right ..]
      dsimp only [v]
      rw [totalDegree_neg]
      apply (totalDegree_mul ..).trans
      have low := (totalDegree_rename_le (Fin.castAdd 1) (geometric (D j))).trans
        (((quadricZeroCentre_shiftPolynomials_homogeneous M B hom j).map ι).totalDegree_le)
      rw [totalDegree_X]; omega
  refine ⟨S,images L Set.univ F cAll deg,Or.inr ⟨by omega,?_⟩,?_⟩
  · have dim := parametrizedImage_dimension (Set.univ : Set (Vec L m)) F
    rw [affineDim_univ] at dim
    change affineDim (parametrizedImage (Set.univ : Set (Vec L m)) F) ≤ ↑(m+N-(N-1))
    simpa only [show m+N-(N-1)=m+1 by omega,Nat.cast_add,Nat.cast_one] using dim
  · intro d v' p u eq
    let a := Fin.append d p
    let a' := extendVec ι a
    let t : Vec L 1 := fun _ ↦ ι u
    refine ⟨a',Set.mem_univ _,t,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left j => simp [F,h,a',a,extendVec,ι,L,-Fin.natAdd_eq_addNat]
    | right j =>
      have mapD : eval a' (geometric (D j))=ι (eval a (D j)) :=
        (eval_map ..).trans (eval₂_comp ι a _).symm
      have orig : v' j + u*quadricZeroCentreShift M B d p j=0 := congrFun eq j
      have val : eval a (D j)=quadricZeroCentreShift M B d p j := quadricZeroCentre_shiftPolynomials_eval M B d p j
      have backV : extendVec ι (Fin.append a v') (j.natAdd m)=ι (v' j) := congrArg ι (Fin.append_right ..)
      change eval (Fin.append a' t) (F (j.natAdd m))=extendVec ι (Fin.append a v') (j.natAdd m)
      rw [show F (j.natAdd m)=v j from Fin.append_right ..,backV]
      simp only [v,map_neg,map_mul,eval_X,eval_rename,
        show Fin.append a' t ∘ Fin.castAdd 1=a' from funext fun i ↦ Fin.append_left ..,mapD,val]
      rw [show Fin.append a' t ((0 : Fin 1).natAdd m)=t 0 from Fin.append_right ..]
      change -(ι u*ι (quadricZeroCentreShift M B d p j))=ι (v' j)
      rw [←map_mul,←map_neg]
      exact congrArg ι (add_eq_zero_iff_eq_neg.mp orig).symm

/-- On p_y nonzero, two compatible values of U force the original
parameters into a uniformly bounded-complexity linear locus of
codimension at least 2N-3. -/
theorem quadricZeroOutput_multipleSupport {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) :
    ∃ T : Set (Vec (Alg k) ((N+3)+N)), complexity T (((N+3)+N)+(((N+3)+N)+1)+1) ∧
      codimAtLeast T (2*N-3) ∧ ∀ (d v : Vec k N) (p : Vec k 3), p 0 ≠ 0 →
        ∀ u t : k, u ≠ t → v+u • quadricZeroCentreShift M B d p=0 → v+t • quadricZeroCentreShift M B d p=0 →
          geomGrid T (Fin.append (Fin.append d p) v) := by
  obtain ⟨W,cap,_,bounds⟩ := quadricZeroCentre_frequencySubspace_support M sym B hom essential
  obtain ⟨T,ct,dt,member⟩ := bounds ⊥
  rw [finrank_bot,Nat.sub_zero] at dt
  refine ⟨T,ct,?_,?_⟩
  · rcases dt with empty | ⟨small,dim⟩
    · exact Or.inl empty
    · refine Or.inr ⟨by omega,dim.trans ?_⟩
      exact_mod_cast Nat.sub_le_sub_left (by omega : 2*N-3 ≤ (N-finrank k W)+N) _
  · intro d v p hp u t ne f g
    obtain ⟨hv,hD⟩ := quadricZeroCentre_twoScalars_in_output (⊥ : Submodule k (Vec k N)) v
      (quadricZeroCentreShift M B d p) ne f g
    exact (member d p v hp).mpr ⟨hv,(bot_le : (⊥ : Submodule k (Vec k N)) ≤ W) hD⟩

end DimensionGrowth
