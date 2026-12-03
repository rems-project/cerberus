val ctype_of_type_name :
  Cerb_location.t ->
  Cerb_frontend.Cabs.type_name ->
  (Cerb_frontend.Ctype.ctype, Cerb_location.t * string) result

val integer_type_of_type_name :
  Cerb_location.t ->
  Cerb_frontend.Cabs.type_name ->
  (Cerb_frontend.IntegerType.integerType, Cerb_location.t * string) result
