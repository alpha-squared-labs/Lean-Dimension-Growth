/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveGrid
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres

/-! The free-scalar tests hold for every original normal frequency. A
full rational normal plane in a bounded geometric fibre has dimension two
in sufficiently large characteristic. Its base therefore retains the whole
displacement and tangent-frequency codimension. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N : ℕ}

theorem normalBaseEnvelope (N b j : ℕ) (cap : j≤(N+2)+N) :
    ∃ B p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (S : Set (Vec (Alg k) ((N+2)+(N+2)))),complexity S b → codimAtLeast S j →
    ∃ Y : Set (Vec (Alg k) ((N+2)+N)),complexity Y B ∧ codimAtLeast Y j ∧
      ∀ (h : Vec k (N+2)) (v : Vec k N),(∀ l : Vec k 2,geomGrid S (Fin.append h (Fin.append v l))) →
        geomGrid Y (Fin.append h v) := by
  let n := N+2
  let m := n+N
  let b' := (m+2)+b
  obtain ⟨B,cover⟩ := largeFibreCover m 2 b' (m-j) 1
  obtain ⟨C,count⟩ := finiteFieldConstructible_count b' 2
  refine ⟨B,⌈C⌉₊,?_⟩
  intro k _ _ large S cx cod
  let K := Alg k
  let L := joinBlocks (K:=K) ((leftBlock n N).comp (leftBlock m 2))
    (joinBlocks ((rightBlock n N).comp (leftBlock m 2)) (rightBlock m 2))
  have read (z : Vec K (m+2)) : L z=Fin.append (front (n:=N) (front (n:=2) z))
      (Fin.append (back (m:=n) (front (n:=2) z)) (back (m:=m) z)) := rfl
  have onto : Function.Surjective L := by
    intro z
    refine ⟨assocBlocks n N 2 z,?_⟩
    have pack {a b} (u : Vec K (a+b)) : Fin.append (front (n:=b) u) (back (m:=a) u)=u := Fin.append_castAdd_natAdd
    simp only [read,assoc_apply,left_append,right_append,pack]
  let Z := L ⁻¹' S
  have cz : complexity Z b' := complexity_linearPullback L cx
  have ds : dimAtMost Z ((m-j+(1+1):ℕ):ℤ) := by
    rcases codimAtLeast_surjectivePreimage L onto cod with empty|⟨_,bound⟩
    · exact Or.inl empty
    apply dimAtMost_of_affineDim_le
    rwa [show m-j+(1+1)=(m+2)-j by dsimp [m,n] at *;omega]
  obtain ⟨Y,cy,dy,incl⟩ := cover K Z cz ds
  refine ⟨Y,cy,Or.inr ⟨cap,affineDim_le_of_dimAtMost dy⟩,?_⟩
  intro h v all
  let ι := algebraMap k K
  let y := extendVec ι (Fin.append h v)
  apply incl
  change ¬dimAtMost {l | Fin.append y l∈Z} (1:ℕ)
  intro low
  have size := (count k {l | Fin.append y l∈Z} 1 (cz.fibre y) low).2
  have map {a c} (u : Vec k a) (v : Vec k c) : extendVec ι (Fin.append u v)=Fin.append (extendVec ι u) (extendVec ι v) := by
    funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have whole : {l : Vec k 2 | geomGrid {w | Fin.append y w∈Z} l}=Set.univ := by
    apply Set.eq_univ_iff_forall.mpr;intro l
    have ok := all l
    change L (Fin.append y (extendVec ι l))∈S
    change extendVec ι (Fin.append h (Fin.append v l))∈S at ok
    simpa only [read,y,map,left_append,right_append] using ok
  rw [whole,Set.ncard_univ,Nat.card_eq_fintype_card,show Fintype.card (Vec k 2)=(Fintype.card k)^2 from by simp [Vec],Nat.cast_pow,pow_one] at size
  have pchar : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
  have lt : C<residueSize k := (Nat.le_ceil C).trans_lt (by unfold residueSize;exact_mod_cast (large.trans_le pchar))
  change residueSize k^2≤C*residueSize k at size
  exact (not_lt_of_ge size) (by rw [pow_two];exact mul_lt_mul_of_pos_right lt (Nat.cast_pos.mpr Fintype.card_pos))

end DimensionGrowth.MovingRadical
