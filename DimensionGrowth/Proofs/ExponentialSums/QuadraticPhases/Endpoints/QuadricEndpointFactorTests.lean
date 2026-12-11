/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorFrame
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence

/-! Integer-polynomial witnesses for a marked endpoint normal, including
three independent directions spanning the transverse radical. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointFactorFrame
variable {n s : ℕ}

abbrev Slots (n s : ℕ) := Fin (FlagFrameLength n s) ⊕ (Fin n ⊕ (Fin s × Fin 3))
abbrev Chart (n s : ℕ) := FlagRankChart n s × ((Fin 4 ↪ Fin s) × (Fin 4 ↪ Fin s)) ×
  ((Fin 3 ↪ Fin s) × (Fin 3 ↪ Fin 3))
abbrev Test (n s : ℕ) := FlagTestIndex n s ⊕ (Unit ⊕ ((Fin s × Fin 3) ⊕ (Fin 3 × (Fin n → Fin 3))))

def frame {R : Type} (z : Slots n s → R) := z ∘ Sum.inl
def normal {R : Type} (z : Slots n s → R) := fun j : Fin n ↦ z (.inr (.inl j))
def kernelFrame {R : Type} (z : Slots n s → R) : Matrix (Fin s) (Fin 3) R :=
  Matrix.of (fun i j ↦ z (.inr (.inr (i,j))))
def pack {R : Type} (z : Vec R (FlagFrameLength n s)) (w : Vec R n) (B : Matrix (Fin s) (Fin 3) R) :
    Slots n s → R := Sum.elim z (Sum.elim w (Function.uncurry B))

def test {R : Type} [CommRing R] (F : Poly R n) (c : Chart n s) (i : Fin n) (z : Slots n s → R) :
    Test n s → R :=
  let v := frame z
  let M := flagBasisEntries v
  let Q := flagQuadricEntries v
  let B := kernelFrame z
  let w := normal z
  Sum.elim (flagTestValue F v c.1.1) (Sum.elim (fun _ ↦ w i - 1) (Sum.elim
    (fun ⟨a,b⟩ ↦ (Mᵀ * Q * M * B) a b)
    (fun ⟨b,g⟩ ↦ polarValue F ((M*B).col b) (projected w i (fun j ↦ ((g j).val : R))))))

def nonvanish {R : Type} [CommRing R] (c : Chart n s) (z : Slots n s → R) :=
  let v := frame z
  let M := flagBasisEntries v
  let G := Mᵀ * flagQuadricEntries v * M
  flagRankValue c.1 v * (G.submatrix c.2.1.1 c.2.1.2).det *
    ((kernelFrame z).submatrix c.2.2.1 c.2.2.2).det

theorem test_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L) (F : Poly R n)
    (c : Chart n s) (i : Fin n) (z : Slots n s → R) (u : Test n s) :
    φ (test F c i z u) = test (map φ F) c i (φ ∘ z) u := by
  rcases u with u | (_ | (⟨a,b⟩ | ⟨b,g⟩))
  · exact flagTestValue_map φ F _ _ _
  · simp [test,normal]
  · change ((flagBasisEntries (frame z))ᵀ * flagQuadricEntries (frame z) * flagBasisEntries (frame z) *
      kernelFrame z).map φ a b = _
    simp only [Matrix.map_mul]; rfl
  · let N := flagBasisEntries (frame z) * kernelFrame z
    have col : φ ∘ N.col b = (flagBasisEntries (frame (φ ∘ z)) * kernelFrame (φ ∘ z)).col b := by
      change (N.map φ).col b = _; rw [show N = _ from rfl,Matrix.map_mul]; rfl
    change φ (polarValue F (N.col b) _) = _
    rw [polarValue_map,col,projected_map]
    have grid : φ ∘ (fun j ↦ ((g j).val : R)) = fun j ↦ ((g j).val : L) := funext fun j ↦ map_natCast φ _
    rw [grid]
    rfl

theorem nonvanish_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (c : Chart n s) (z : Slots n s → R) : φ (nonvanish c z) = nonvanish c (φ ∘ z) := by
  simp only [nonvanish,map_mul,flagRankValue_map,RingHom.map_det_submatrix,Matrix.map_mul]
  rfl

theorem toChart {k : Type} [Field k] [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (full : effective F = n) (width : s + 3 = n) (seven : s = 7) (c : Chart n s)
    (i : Fin n) (z : Slots n s → k) (eq : ∀ u, test F c i z u = 0) (open' : nonvanish c z ≠ 0) :
    normal z ∈ quadricEndpointFactorChart F i := by
  let v := frame z
  let M := flagBasisEntries v
  let Q := flagQuadricEntries v
  let B := kernelFrame z
  let S := M.mulVecLin.range
  let A := restrictedMatrixRadical Q S
  let G := Mᵀ*Q*M
  let N := M*B
  have tests := (flagTestValue_iff F v c.1.1).mp (fun u ↦ eq (.inl u))
  have nz := left_ne_zero_of_mul (left_ne_zero_of_mul open')
  have mf := (flagFrame_rank_iff_minor M s).mpr ⟨c.1.2.1.1,c.1.2.1.2,left_ne_zero_of_mul nz⟩
  have rk := (flagFrame_rank_iff_minor G 4).mpr ⟨c.2.1.1,c.2.1.2,right_ne_zero_of_mul (left_ne_zero_of_mul open')⟩
  have bf := (flagFrame_rank_iff_minor B 3).mpr ⟨c.2.2.1,c.2.2.2,right_ne_zero_of_mul open'⟩
  have ⟨dim,flag⟩ := flagFrame_to_normalFlag F hom M Q _ tests mf
  have gd : G*B = 0 := Matrix.ext (fun a b ↦ eq (.inr (.inr (.inl (a,b)))))
  have mr : M.rank = s := le_antisymm (by simpa using M.rank_le_card_width) mf
  have br : B.rank = 3 := le_antisymm (by simpa using B.rank_le_card_width) bf
  have pres : N.mulVecLin.range = A := present mr br gd (by change s ≤ G.rank + 3; omega)
  have ar : finrank k A = 3 := by
    have inj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by
      have rr := M.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,finrank_fin_fun,mr] at rr; omega))
    rw [←pres,show N = M*B from rfl,Matrix.mulVecLin_mul,LinearMap.range_comp,
      ←(Submodule.equivMapOfInjective M.mulVecLin inj B.mulVecLin.range).finrank_eq,finrank_range_mulVecLin,br]
  have pivot : normal z i = 1 := sub_eq_zero.mp (eq (.inr (.inl ())))
  refine ⟨pivot,A,S,_,G.rank,flag,dim ▸ width,by omega,by rw [full,ar];omega,?_⟩
  intro a ha x hx
  let L := dotProductEquiv k (Fin n) (gradientAt F x)
  have vanish (b) : L (N.col b) = 0 := by
    have vanish := (grid_iff hom (N.col b) (normal z) i pivot).mp
      (fun g ↦ eq (.inr (.inr (.inr (b,g))))) x hx
    rw [eval_polar_eq_dot_gradient] at vanish
    change N.col b ⬝ᵥ gradientAt F x = 0 at vanish
    exact (dotProduct_comm ..).trans vanish
  have sub : N.mulVecLin.range ≤ L.ker := by
    rw [N.range_mulVecLin]; exact Submodule.span_le.mpr (Set.range_subset_iff.mpr vanish)
  rw [eval_polar_eq_dot_gradient]
  change a ⬝ᵥ gradientAt F x = 0
  exact (dotProduct_comm ..).trans (sub (pres ▸ ha) : L a = 0)

end DimensionGrowth.EndpointFactorFrame
