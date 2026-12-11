/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourTangentIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! Adding the nonzero normal displacement on a radical quadric
and the final frequency hyperplane leaves eleven original dimensions. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] [Field k] in
private theorem appendBlocks {a b : ℕ} (x : Vec k (a+b)) : Fin.append (front (n:=b) x) (back (m:=a) x)=x :=
  Fin.append_castAdd_natAdd

omit [NeZero (2:k)] in
theorem frequencyHyperplane (p : Vec k 3) (first : p 0≠0) (c : k) :
    dimAtMost {l : Vec k 3 | c+dot l p=0} 2 := by
  let L := functionalPolynomial (dotProductEquiv k (Fin 3) p)
  let f := C c+L
  have ev (l : Vec k 3) : eval l f=c+dot l p := by rw [show f=C c+L from rfl,map_add,eval_C,
    show eval l L=dot p l from eval_functionalPolynomial ..,show dot p l=dot l p from dotProduct_comm p l]
  have nz : f≠0 := by
    intro z
    have a := ev 0
    have b := ev (Pi.single 0 1)
    rw [z,map_zero] at a b
    change 0=c+(0:Vec k 3) ⬝ᵥ p at a
    change 0=c+Pi.single (0:Fin 3) (1:k) ⬝ᵥ p at b
    rw [zero_dotProduct,add_zero] at a
    rw [single_dotProduct,one_mul,←a,zero_add] at b
    exact first b.symm
  apply dimAtMost_subset (d:=2) (T:={x : Vec k 3 | eval x f=0}) _ (hypersurface_dimAtMost (d:=2) nz)
  intro l hl;exact (ev l).trans hl

theorem openIncidence (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x)
    (Q : Poly k 3) (nz : Q≠0) (O : Vec k 3 → Vec k 6)
    (Z : Set (Vec k (3+((6+6)+3)))) {b : ℕ} (cx : complexity Z b) (nonzeroGradient : Bool)
    (on : ∀ (p : Vec k 3) (t : Vec k (6+6)) (l : Vec k 3),Fin.append p (Fin.append t l)∈Z →
      let d := front (n:=6) t;let v := back (m:=6) t;let T := (2*p 0) • (M*ᵥd)+O p
      p 0≠0 ∧ eval p Q=0 ∧ O p∈M.mulVecLin.range ∧ (if nonzeroGradient then T≠0 else T=0) ∧
        eval T P=0 ∧ v∈M.mulVecLin.range ∧ eval v P=0 ∧ (∀ g : Vec k 6,M*ᵥg=T → dot g v=0) ∧
        dot v d+dot l p=0) : dimAtMost Z 11 := by
  apply incidence_dimension_over_head (m:=3) (n:=12+3) (a:=2) (d:=9) Z cx _ (hypersurface_dimAtMost (d:=2) nz)
  · intro z hz
    let p := front (n:=15) z
    let w := back (m:=3) (n:=15) z
    have mem : Fin.append p (Fin.append (front (n:=3) w) (back (m:=12) w))∈Z := by
      rw [appendBlocks,show Fin.append p w=z from appendBlocks z];exact hz
    exact (on _ _ _ mem).2.1
  intro p
  let W := {w : Vec k ((6+6)+3) | Fin.append p w∈Z}
  have cw : complexity W b := cx.fibre p
  let X := (fun w : Vec k ((6+6)+3) ↦ front (n:=3) w) '' W
  obtain ⟨e,project⟩ := constructibleCoordinateImage_bound 15 12 b (Fin.castAdd 3)
  have cX : complexity X e := project k W cw
  have enter (t : Vec k (6+6)) (ht : t∈X) : ∃ l : Vec k 3,Fin.append p (Fin.append t l)∈Z := by
    obtain ⟨w,hw,rfl⟩ := ht
    exact ⟨back (m:=12) w,by rw [appendBlocks];exact hw⟩
  by_cases empty : W=∅
  · exact Or.inl empty
  obtain ⟨w,hw⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have some := on p (front (n:=3) w) (back (m:=12) w) (by rw [appendBlocks];exact hw)
  have unit := mul_ne_zero (NeZero.ne (2:k)) some.1
  have DX : dimAtMost X (7:ℕ) := by
    cases nonzeroGradient
    · have dim := zeroTangentPairs M rk _ unit (O p) X cX (fun t ht ↦ by
        obtain ⟨l,hl⟩ := enter t ht
        have facts := on p t l hl
        exact ⟨facts.2.2.2.1,facts.2.2.2.2.2.1⟩)
      exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (d:=6) dim).trans (by norm_num))
    · exact nonzeroTangentPairs M sym rk P ev _ unit _ some.2.2.1 X cX (fun t ht ↦ by
        obtain ⟨l,hl⟩ := enter t ht
        have facts := on p t l hl
        exact ⟨facts.2.2.2.1,facts.2.2.2.2.1,facts.2.2.2.2.2.1,
          facts.2.2.2.2.2.2.1,facts.2.2.2.2.2.2.2.1⟩)
  apply incidence_dimension_over_head (m:=6+6) (n:=3) (a:=7) (d:=2) W cw X DX (fun w hw ↦ ⟨w,hw,rfl⟩)
  intro t
  apply dimAtMost_subset (d:=2) _ (frequencyHyperplane p some.1 (dot (back (m:=6) t) (front (n:=6) t)))
  intro l hl;exact (on p t l hl).2.2.2.2.2.2.2.2

end DimensionGrowth.NineRankFour
