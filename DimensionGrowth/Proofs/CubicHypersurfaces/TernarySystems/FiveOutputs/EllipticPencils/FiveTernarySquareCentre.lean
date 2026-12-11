/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine

/-! The projected symmetric square with a rank-one projection centre.
On the open where the binary displacement is nonzero, an output line
forces three independent conditions in the five frequency coordinates. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The projected Veronese coordinates after removing the pure z-square. -/
def ternarySquareCentreMap {R : Type*} [CommRing R] (x : Vec R 3) : Vec R 5 :=
  ![x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 2 * x 0, x 2 * x 1]

private def ruledOutput {R : Type*} [CommRing R] (x : Vec R 3) (a b : R) : Vec R 5 :=
  ![a * x 0 ^ 2, a * x 0 * x 1, a * x 1 ^ 2, b * x 0, b * x 1]

private theorem aligned {k : Type} [Field k] (p q z A B C l m : k) (np : p ≠ 0)
    (det : A*C-B^2 = 0)
    (quad : A*q^2+C*p^2-2*B*p*q = 0)
    (mixed : p^2*m-p*q*l+z*(q*A-p*B) = 0) :
    ∃ a b : k, A = a*p^2 ∧ B = a*p*q ∧ C = a*q^2 ∧ l = b*p ∧ m = b*q := by
  have square : (p*B-q*A)^2 = 0 := by linear_combination A*quad - p^2*det
  have align : p*B-q*A = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp square
  refine ⟨A/p^2, l/p, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination align
  · field_simp
    linear_combination quad + 2*q*align
  · field_simp
  · field_simp
    apply mul_left_cancel₀ np
    linear_combination mixed + z*align

private theorem closedImageMinors {k : Type} [Field k] (M : NormalForms k 3 5)
    (model : ∀ x, M.mapValue x = ternarySquareCentreMap x) (y : Vec k 5)
    (member : y ∈ zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    y 0*y 2-y 1^2 = 0 ∧ y 0*y 4-y 1*y 3 = 0 ∧ y 1*y 4-y 2*y 3 = 0 := by
  have identity (g : Poly k 5) (law : ∀ x : Vec k 3, eval (ternarySquareCentreMap x) g = 0) :
      eval y g = 0 := member g (by rintro _ ⟨x, rfl⟩; rw [model]; exact law x)
  have det (i j l : Fin 5) : eval y ((X i*X j-X l^2 : Poly k 5)) = y i*y j-y l^2 := by simp
  have cross (i j l h : Fin 5) : eval y ((X i*X j-X l*X h : Poly k 5)) = y i*y j-y l*y h := by simp
  refine ⟨(det 0 2 1).symm.trans (identity _ ?_),
    (cross 0 4 1 3).symm.trans (identity _ ?_), (cross 1 4 2 3).symm.trans (identity _ ?_)⟩
  all_goals intro x; simp [ternarySquareCentreMap]; ring

/-- At a nonzero binary displacement P, the two-dimensional endpoint
stratum forces V=μ PPᵀ and ν=η P on the original output frequency. -/
theorem fiveTernary_squareCentre_alignment {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 5) (model : ∀ x, M.mapValue x = ternarySquareCentreMap x)
    (p : Vec k 3) (v : Vec k 5) (nonzero : p 0 ≠ 0 ∨ p 1 ≠ 0)
    (dim : 2 ≤ affineDim (twoEndpointFiber M p v)) :
    ∃ a b : k, v = ![a*p 0^2, a*p 0*p 1, a*p 1^2, b*p 0, b*p 1] := by
  have span := fiveTernary_twoEndpoint_outputLine M (by decide) p v dim
  have atV := closedImageMinors M model v (by simpa using span 1 0)
  have atSum := closedImageMinors M model (v+M.mapValue p) (by simpa using span 1 1)
  rw [model] at atSum
  change (v 0+p 0^2)*(v 2+p 1^2) - (v 1+p 0*p 1)^2 = 0 ∧
    (v 0+p 0^2)*(v 4+p 2*p 1) - (v 1+p 0*p 1)*(v 3+p 2*p 0) = 0 ∧
    (v 1+p 0*p 1)*(v 4+p 2*p 1) - (v 2+p 1^2)*(v 3+p 2*p 0) = 0 at atSum
  have polar : v 0*p 1^2+v 2*p 0^2-2*v 1*p 0*p 1 = 0 := by linear_combination atSum.1 - atV.1
  have first : p 0^2*v 4-p 0*p 1*v 3+p 2*(p 1*v 0-p 0*v 1) = 0 := by
    linear_combination atSum.2.1-atV.2.1
  have second : p 1^2*v 3-p 1*p 0*v 4+p 2*(p 0*v 2-p 1*v 1) = 0 := by
    linear_combination atV.2.2-atSum.2.2
  rcases nonzero with nx | ny
  · obtain ⟨a,b,Z,O,T,Th,F⟩ := aligned _ _ _ _ _ _ _ _ nx atV.1 polar first
    refine ⟨a,b,funext fun i ↦ ?_⟩
    fin_cases i <;> assumption
  · obtain ⟨a,b,T,O,Z,F,Th⟩ := aligned (p 1) (p 0) (p 2) (v 2) (v 1) (v 0) (v 4) (v 3) ny
      (by linear_combination atV.1) (by linear_combination polar) second
    refine ⟨a,b,funext fun i ↦ ?_⟩
    have O' : v 1 = a*p 0*p 1 := O.trans (by ring)
    fin_cases i <;> assumption

/-- In the original three displacement and five output coordinates the
preceding locus is at most five-dimensional, giving codimension three. -/
theorem fiveTernary_squareCentre_parameterDimension {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 5) (model : ∀ x, M.mapValue x = ternarySquareCentreMap x) :
    dimAtMost {z : Vec k (3+5) | (front z 0 ≠ 0 ∨ front z 1 ≠ 0) ∧
      2 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 5 := by
  let p : Fin 3 → Poly k (3+2) := fun i ↦ X (i.castAdd 2)
  let G := Fin.append p (ruledOutput p (X ((0 : Fin 2).natAdd 3)) (X ((1 : Fin 2).natAdd 3)))
  apply dimAtMost_subset (T := parametrizedImage (Set.univ : Set (Vec k 3)) G)
  · intro z hz
    obtain ⟨a,b,eq⟩ := fiveTernary_squareCentre_alignment M model (front z) (back z) hz.1 hz.2
    refine ⟨front z, Set.mem_univ _, ![a,b], funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simp [G, p, front]
    | right i =>
      change eval _ (G (i.natAdd 3)) = back z i
      rw [show G (i.natAdd 3) = ruledOutput p (X ((0 : Fin 2).natAdd 3)) (X ((1 : Fin 2).natAdd 3)) i from Fin.append_right .., eq]
      have atP (j : Fin 3) : eval (Fin.append (front z) ![a,b]) (p j) = front z j := by simp [p]
      have val0 : eval (Fin.append (front z) ![a,b]) (X ((0 : Fin 2).natAdd 3)) = a := (eval_X _).trans (Fin.append_right _ _ 0)
      have val1 : eval (Fin.append (front z) ![a,b]) (X ((1 : Fin 2).natAdd 3)) = b := (eval_X _).trans (Fin.append_right _ _ 1)
      let t := Fin.append (front z) ![a,b]
      let U : Poly k (3+2) := X ((0 : Fin 2).natAdd 3)
      let V : Poly k (3+2) := X ((1 : Fin 2).natAdd 3)
      fin_cases i
      · change eval t (U*p 0^2) = a*front z 0^2
        rw [map_mul, map_pow, val0, atP]
      · change eval t (U*p 0*p 1) = a*front z 0*front z 1
        rw [map_mul, map_mul, val0, atP, atP]
      · change eval t (U*p 1^2) = a*front z 1^2
        rw [map_mul, map_pow, val0, atP]
      · change eval t (V*p 0) = b*front z 0
        rw [map_mul, val1, atP]
      · change eval t (V*p 1) = b*front z 1
        rw [map_mul, val1, atP]
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension (Set.univ : Set (Vec k 3)) G).trans (by rw [affineDim_univ]; norm_num)

private theorem ternaryClosedImage_dim {k : Type} [Field k] [IsAlgClosed k] {f : ℕ} (M : NormalForms k 3 f) :
    affineDim (zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) ≤ 3 := by
  let S := Set.range M.mapValue
  have ideals : vanishingIdeal k (zeroLocus k (vanishingIdeal k S)) = vanishingIdeal k S :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S)) (le_vanishingIdeal_zeroLocus _)
  change ringKrullDim (Poly k f ⧸ vanishingIdeal k (zeroLocus k (vanishingIdeal k S))) ≤ _
  rw [ideals]
  let P (i : Fin f) := rename (Fin.castAdd 0) (M.outputs i)
  have cover : S ⊆ parametrizedImage (Set.univ : Set (Vec k 3)) P := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, Set.mem_univ _, Fin.elim0, funext fun i ↦ by simp [P, NormalForms.mapValue]⟩
  exact (affineDim_mono cover).trans ((parametrizedImage_dimension _ P).trans (by simp [affineDim_univ]))

/-- When the binary part of p vanishes, its two zero coordinates and
the three-dimensional closed image leave at most four parameters. -/
theorem fiveTernary_squareCentre_axisDimension {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 3 5) :
    dimAtMost {z : Vec k (3+5) | front z 0 = 0 ∧ front z 1 = 0 ∧
      2 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 4 := by
  let Z := zeroLocus k (vanishingIdeal k (Set.range M.mapValue))
  let P : Fin 3 → Poly k (5+1) := ![0, 0, X ((0 : Fin 1).natAdd 5)]
  let G := Fin.append P (fun i : Fin 5 ↦ (X (i.castAdd 1) : Poly k (5+1)))
  apply dimAtMost_subset (T := parametrizedImage Z G)
  · intro z hz
    have v : back z ∈ Z := by
      simpa only [one_smul, zero_smul, add_zero] using fiveTernary_twoEndpoint_outputLine M (by decide) (front z) (back z) hz.2.2 1 0
    refine ⟨back z, v, ![front z 2], funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i =>
      change eval _ (G (i.castAdd 5)) = front z i
      rw [show G (i.castAdd 5) = P i from Fin.append_left ..]
      have last : eval (Fin.append (back z) ![front z 2]) (X ((0 : Fin 1).natAdd 5)) = front z 2 :=
        (eval_X _).trans (Fin.append_right _ _ 0)
      fin_cases i <;> first | exact (map_zero _).trans hz.1.symm | exact (map_zero _).trans hz.2.1.symm | exact last
    | right i => simp [G, back]
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension Z G).trans (show affineDim Z+1 ≤ 4 from
      (add_le_add_left (ternaryClosedImage_dim M) (1 : WithBot ℕ∞)).trans (le_of_eq (by norm_num)))

/-- Above any displacement, an output proportional to its quadratic
value leaves at most one further parameter. -/
theorem ternaryEndpoint_proportional_dimension {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}
    (M : NormalForms k 3 f) : dimAtMost {z : Vec k (3+f) |
      ∃ c : k, back z = c • M.mapValue (front z)} 4 := by
  let P : Fin 3 → Poly k (3+1) := fun i ↦ X (i.castAdd 1)
  let Q (j : Fin f) : Poly k (3+1) := X ((0 : Fin 1).natAdd 3) * rename (Fin.castAdd 1) (M.outputs j)
  let G := Fin.append P Q
  apply dimAtMost_subset (T := parametrizedImage (Set.univ : Set (Vec k 3)) G)
  · rintro z ⟨c, eq⟩
    refine ⟨front z, Set.mem_univ _, ![c], funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simp [G, P, front]
    | right j =>
      change eval _ (G (j.natAdd 3)) = back z j
      rw [show G (j.natAdd 3) = Q j from Fin.append_right P Q j, eq]
      change eval _ (X ((0 : Fin 1).natAdd 3) * rename (Fin.castAdd 1) (M.outputs j)) =
        c * eval (front z) (M.outputs j)
      rw [map_mul, eval_X, Fin.append_right, eval_rename]
      exact congrArg (fun w ↦ c * eval w (M.outputs j)) (funext (Fin.append_left (front z) ![c]))
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension (Set.univ : Set (Vec k 3)) G).trans (by rw [affineDim_univ]; norm_num)

/-- For a rank-one projection centre, the entire two-dimensional
double-endpoint stratum has codimension at least three in eight
parameters. The displacement-axis and proportional pieces individually
have codimension at least four. -/
theorem fiveTernary_squareCentre_codimension {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 5) (model : ∀ x, M.mapValue x = ternarySquareCentreMap x) :
    codimAtLeast {z : Vec k (3+5) | 2 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 3 := by
  let A := {z : Vec k (3+5) | (front z 0 ≠ 0 ∨ front z 1 ≠ 0) ∧
    2 ≤ affineDim (twoEndpointFiber M (front z) (back z))}
  let B := {z : Vec k (3+5) | front z 0 = 0 ∧ front z 1 = 0 ∧
    2 ≤ affineDim (twoEndpointFiber M (front z) (back z))}
  have b : dimAtMost B 5 := dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (d := 4)
    (fiveTernary_squareCentre_axisDimension M)).trans (by decide : (4 : WithBot ℕ∞) ≤ 5))
  have union := dimAtMost_union (fiveTernary_squareCentre_parameterDimension M model) b
  refine Or.inr ⟨by decide, ?_⟩
  apply (affineDim_mono (T := A ∪ B) ?_).trans (affineDim_le_of_dimAtMost (d := 5) union)
  intro z hz
  by_cases normal : front z 0 ≠ 0 ∨ front z 1 ≠ 0
  · exact Or.inl ⟨normal, hz⟩
  · push Not at normal
    exact Or.inr ⟨normal.1, normal.2, hz⟩

end DimensionGrowth
