import Solution

/-! Axiom audit of every frozen theorem of `domains/terrio_codec_l1code` (`comparator.json`).
Run from the pack root: `lake env lean spec/PrintAxioms.lean`. Each line must read
`depends on axioms: [propext, Classical.choice, Quot.sound]` (or a subset);
`scripts/check_l1code_hygiene.py --axioms-from <log>` enforces it. -/

#print axioms FloodProofsTerrioCodec.predictor2_encode_spec
#print axioms FloodProofsTerrioCodec.predictor2_decode_spec
#print axioms FloodProofsTerrioCodec.predictor2_decode_encode
#print axioms FloodProofsTerrioCodec.predictor2_encode_decode
#print axioms FloodProofsTerrioCodec.predictor3_encode_spec
#print axioms FloodProofsTerrioCodec.predictor3_decode_spec
#print axioms FloodProofsTerrioCodec.predictor3_decode_encode
#print axioms FloodProofsTerrioCodec.predictor3_encode_decode
#print axioms FloodProofsTerrioCodec.float_planes_eq_sequential
#print axioms FloodProofsTerrioCodec.insertion_sort_u32_sorted_perm
#print axioms FloodProofsTerrioCodec.insertion_sort_u32_eq_sort_model
#print axioms FloodProofsTerrioCodec.build_tree_parents
#print axioms FloodProofsTerrioCodec.compute_length_counts_kraft_exact
#print axioms FloodProofsTerrioCodec.compute_length_counts_needs_tree
#print axioms FloodProofsTerrioCodec.make_huffman_code_length_bound_and_kraft
#print axioms FloodProofsTerrioCodec.make_huffman_code_canonical
#print axioms FloodProofsTerrioCodec.make_huffman_code_prefix_free
#print axioms FloodProofsTerrioCodec.make_huffman_code_canonical_codes_fit
#print axioms FloodProofsTerrioCodec.decode_symbol_left_inverse
#print axioms FloodProofsTerrioCodec.predictor2_encode_point
#print axioms FloodProofsTerrioCodec.predictor2_encode_point_tail
#print axioms FloodProofsTerrioCodec.predictor2_decode_point
#print axioms FloodProofsTerrioCodec.predictor3_encode_point
#print axioms FloodProofsTerrioCodec.predictor3_decode_point
#print axioms FloodProofsTerrioCodec.make_huffman_code_point
#print axioms FloodProofsTerrioCodec.decode_symbol_point
