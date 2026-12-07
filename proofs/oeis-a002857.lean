import OMAStatements.S_oeis_a002857

/-!
R. J. Mathar's identity for Post functions (OEIS A002857).
Statement #18350, original proof #24151, earlier shortening #34425.
We transport the truth table to its family of supports by a single equivalence.
Permuting the vertices acts on both levels of the family by the induced finite-set
equivalence. Membership of the full set therefore descends to unlabeled covers.
-/

namespace OMA.PostCovers
open OMA.S_oeis_a002857 Finset
open scoped Classical

private abbrev Family (n : ℕ) := Finset (Finset (Fin n))

private def vector {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)

private def family {n : ℕ} : ((Fin n → Bool) → Bool) ≃ Family n where
  toFun f := univ.filter fun s => f (vector s)
  invFun H v := decide (univ.filter (fun i => v i) ∈ H)
  left_inv f := by
    funext v
    have h : vector (univ.filter (fun i => v i)) = v := by ext i; simp [vector]
    simp [h]
  right_inv H := by ext s; simp [vector]

private theorem mem_family {n : ℕ} (f : (Fin n → Bool) → Bool) (s : Finset (Fin n)) :
    s ∈ family f ↔ f (vector s) = true := by simp [family]

private theorem mem_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (H : Family n) :
    s ∈ permActHypergraph σ H ↔ s.map σ.symm.toEmbedding ∈ H := by
  change s ∈ H.image σ.finsetCongr.toEmbedding ↔ _
  rw [← Finset.map_eq_image, Finset.mem_map_equiv]
  rfl

private theorem equivariant {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    family (permActBoolFn σ f) = permActHypergraph σ (family f) := by
  ext s
  rw [mem_act]
  have hv : vector s ∘ σ = vector (s.map σ.symm.toEmbedding) := by
    funext i
    simp [vector, Finset.mem_map_equiv]
  rw [mem_family, mem_family]
  change f (vector s ∘ σ) = true ↔ _
  rw [hv]

private theorem hypergraphEquiv_univ_iff {n : ℕ} {H K : Family n}
    (h : hypergraphEquiv n H K) : univ ∈ H ↔ univ ∈ K := by
  obtain ⟨σ, rfl⟩ := h
  simp [mem_act]

private def IsImproperCover (n : ℕ) (H : Family n) := IsCover n H ∧ univ ∈ H

private theorem post_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPostBoolFn n f ↔ IsImproperCover n (family f) := by
  have he : vector (∅ : Finset (Fin n)) = fun _ => false := by ext; simp [vector]
  have hu : vector (univ : Finset (Fin n)) = fun _ => true := by ext; simp [vector]
  have h : IsPostBoolFn n f ↔ ∅ ∉ family f ∧ univ ∈ family f := by
    simp [IsPostBoolFn, family, he, hu]
  rw [h]
  exact ⟨fun ⟨a,b⟩ => ⟨⟨a,fun i => ⟨univ,b,mem_univ i⟩⟩,b⟩, fun h => ⟨h.1.1,h.2⟩⟩

lemma solve_a002857 :
    ∀ n : ℕ, 1 ≤ n → a002857 n = a055621 n - a055152 n := by
  intro n _
  let QPost := Quot (fun x y : { f : (Fin n → Bool) → Bool // IsPostBoolFn n f } =>
    boolFnEquiv n x.val y.val)
  let QCov := Quot (fun x y : { H : Finset (Finset (Fin n)) // IsCover n H } =>
    hypergraphEquiv n x.val y.val)
  let QProp := Quot (fun x y : { H : Finset (Finset (Fin n)) // IsProperCover n H } =>
    hypergraphEquiv n x.val y.val)
  let QImprop := Quot (fun x y : { H : Finset (Finset (Fin n)) // IsImproperCover n H } =>
    hypergraphEquiv n x.val y.val)

  have e1 : QPost ≃ QImprop := by
    apply Quot.congr (family.subtypeEquiv post_iff)
    intro f g
    change (∃ σ, permActBoolFn σ f.val = g.val) ↔
      ∃ σ, permActHypergraph σ (family f.val) = family g.val
    exact exists_congr fun σ => by rw [← equivariant, family.injective.eq_iff]
  -- Equivalence 2: `QCov ≃ QProp ⊕ QImprop`
  have e2 : QCov ≃ QProp ⊕ QImprop := by
    let toSum : { H : Finset (Finset (Fin n)) // IsCover n H } → QProp ⊕ QImprop := fun x =>
      if hu : Finset.univ ∈ x.val then
        Sum.inr (Quot.mk _ ⟨x.val, x.property, hu⟩)
      else
        Sum.inl (Quot.mk _ ⟨x.val, x.property, hu⟩)
    have htoSum : ∀ x y : { H : Finset (Finset (Fin n)) // IsCover n H },
        hypergraphEquiv n x.val y.val → toSum x = toSum y := by
      intro x y hxy
      have hiff := hypergraphEquiv_univ_iff hxy
      dsimp only [toSum]
      by_cases hx : Finset.univ ∈ x.val
      · have hy : Finset.univ ∈ y.val := hiff.mp hx
        rw [dif_pos hx, dif_pos hy]
        exact congr_arg Sum.inr (Quot.sound hxy)
      · have hy : Finset.univ ∉ y.val := fun h => hx (hiff.mpr h)
        rw [dif_neg hx, dif_neg hy]
        exact congr_arg Sum.inl (Quot.sound hxy)
    let fromSum : QProp ⊕ QImprop → QCov := Sum.elim
      (Quot.lift (fun x => Quot.mk _ ⟨x.val, x.property.1⟩) (fun _ _ h => Quot.sound h))
      (Quot.lift (fun x => Quot.mk _ ⟨x.val, x.property.1⟩) (fun _ _ h => Quot.sound h))
    refine
      { toFun := Quot.lift toSum htoSum
        invFun := fromSum
        left_inv := fun q => by
          induction q using Quot.ind with
          | _ x =>
            change fromSum (toSum x) = Quot.mk _ x
            dsimp only [toSum, fromSum]
            split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with qp | qi
          · induction qp using Quot.ind with
            | _ x =>
              change toSum ⟨x.val, x.property.1⟩ = Sum.inl (Quot.mk _ x)
              dsimp only [toSum]
              rw [dif_neg x.property.2]
          · induction qi using Quot.ind with
            | _ x =>
              change toSum ⟨x.val, x.property.1⟩ = Sum.inr (Quot.mk _ x)
              dsimp only [toSum]
              rw [dif_pos x.property.2] }
  -- Both `QProp` and `QImprop` are finite (quotients of finite subtypes).
  have : Finite QProp := Finite.of_surjective _ Quot.mk_surjective
  have : Finite QImprop := Finite.of_surjective _ Quot.mk_surjective
  have hsum : Nat.card QCov = Nat.card QProp + Nat.card QImprop := by
    rw [Nat.card_congr e2, Nat.card_sum]
  have hpost : Nat.card QPost = Nat.card QImprop := Nat.card_congr e1
  change Nat.card QPost = Nat.card QCov - Nat.card QProp
  omega

end OMA.PostCovers

theorem OMA.solution : type_of% @OMA.S_oeis_a002857.main :=
  OMA.PostCovers.solve_a002857
