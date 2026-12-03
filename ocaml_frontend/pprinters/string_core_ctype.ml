let string_of_ctype ty =
  Pp_utils.to_plain_string (Pp_ail.pp_ctype_core ty)
